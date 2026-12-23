module

public import Mathlib.Tactic
public import EntropyFiber.Machine
public import EntropyFiber.Multiply.Fast
public import EntropyFiber.Multiply.Interface

@[expose] public section
namespace EntropyFiber.Division

/-- Explicit conditional interface: no division assumption. -/
structure FastMultiply where
  program : Cmd
  output : ℤ × ℤ → Cmd.Store
  correct : ∀ x, output x 0 = intBits (x.1 * x.2)
  affordable : Cmd.Affordable program
    (fun x => (intBits x.1).length + (intBits x.2).length)
    (fun _ => 1)
    (fun x r => if r = 1 then intBits x.1
      else if r = 2 then intBits x.2 else []) output

/-- Reference Euclidean division; no machine-time claim. -/
def divRem (a b : ℤ) : ℤ × ℤ := (a / b, a % b)

theorem divRem_spec (a b : ℤ) (hb : 0 < b) :
    a = b * (divRem a b).1 + (divRem a b).2 ∧
    0 ≤ (divRem a b).2 ∧ (divRem a b).2 < b := by
  simp only [divRem]
  exact ⟨by have h := Int.emod_add_ediv_mul a b; nlinarith, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hb⟩

theorem quotient_unique (a b q r : ℤ) (hb : 0 < b)
    (heq : a = b * q + r) (hr : 0 ≤ r) (hlt : r < b) :
    divRem a b = (q, r) := by
  have h := divRem_spec a b hb
  have hq : (divRem a b).1 = q := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hq | hq <;> nlinarith
  have hr' : (divRem a b).2 = r := by nlinarith [h.1]
  exact Prod.ext hq hr'

def floorDiv (a b : ℤ) : ℤ := a / b
def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

theorem floor_bounds (a b : ℤ) (hb : 0 < b) :
    b * floorDiv a b ≤ a ∧ a < b * (floorDiv a b + 1) := by
  have h := divRem_spec a b hb
  simp only [divRem, floorDiv] at *
  constructor <;> nlinarith

theorem ceil_bounds (a b : ℤ) (hb : 0 < b) :
    b * (ceilDiv a b - 1) < a ∧ a ≤ b * ceilDiv a b := by
  have h := floor_bounds (-a) b hb
  simp only [floorDiv, ceilDiv] at *
  constructor <;> nlinarith

/-- Unreduced representation with a strictly positive denominator. -/
structure Fraction where
  num : ℤ
  den : ℕ
  positive : 0 < den

def Fraction.value (x : Fraction) : ℚ := x.num / x.den

def Fraction.mul (x y : Fraction) : Fraction :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.positive y.positive⟩

def Fraction.add (x y : Fraction) : Fraction :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den,
    Nat.mul_pos x.positive y.positive⟩

theorem Fraction.mul_value (x y : Fraction) :
    (x.mul y).value = x.value * y.value := by
  simp [Fraction.mul, Fraction.value, div_mul_div_comm]

theorem Fraction.add_value (x y : Fraction) :
    (x.add y).value = x.value + y.value := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt x.positive)
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt y.positive)
  simp only [Fraction.add, Fraction.value, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Nat.cast_mul]
  field_simp

/-- Consume the most significant end first, by unwinding recursion. -/
def scan (b : ℤ) : List Bool → ℤ × ℤ
  | [] => (0, 0)
  | bit :: xs =>
    let p := scan b xs
    let r := 2 * p.2 + (if bit then 1 else 0)
    if r < b then (2 * p.1, r) else (2 * p.1 + 1, r - b)

theorem scan_spec (b : ℤ) (hb : 0 < b) (xs : List Bool) :
    (value xs : ℤ) = b * (scan b xs).1 + (scan b xs).2 ∧
    0 ≤ (scan b xs).2 ∧ (scan b xs).2 < b := by
  induction xs with
  | nil => simp [scan, value, hb]
  | cons bit xs ih =>
    have hv : value (bit :: xs) = Nat.bit bit (value xs) := rfl
    rw [hv, scan]
    obtain ⟨he, hl, hu⟩ := ih
    cases bit <;> simp [Nat.bit] <;> split <;> simp <;> constructor
      <;> first | nlinarith | omega

def signedScan (a b : ℤ) : ℤ × ℤ :=
  let p := scan b (natBits a.natAbs)
  if a < 0 then
    if p.2 = 0 then (-p.1, 0) else (-p.1 - 1, b - p.2)
  else p

theorem signedScan_correct (a b : ℤ) (hb : 0 < b) :
    signedScan a b = divRem a b := by
  obtain ⟨he, hl, hu⟩ := scan_spec b hb (natBits a.natAbs)
  rw [value_natBits] at he
  unfold signedScan
  dsimp only
  split
  · have ha : (a.natAbs : ℤ) = -a := by omega
    split <;> symm <;> apply quotient_unique _ _ _ _ hb <;> first | omega | nlinarith
  · symm
    exact quotient_unique _ _ _ _ hb (by omega) hl hu

theorem product_size (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

def Fraction.width (x : Fraction) := max x.num.natAbs.size x.den.size

theorem Fraction.mul_width (x y : Fraction) :
    (x.mul y).width ≤ x.width + y.width := by
  simp only [width, Fraction.mul, Int.natAbs_mul]
  have := product_size x.num.natAbs y.num.natAbs
  have := product_size x.den y.den
  omega

theorem Fraction.add_width (x y : Fraction) :
    (x.add y).width ≤ x.width + y.width + 1 := by
  apply max_le
  · rw [Nat.size_le, pow_succ]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have ha : x.num.natAbs * y.den < 2 ^ (x.width + y.width) :=
      Nat.size_le.mp ((product_size _ _).trans (by unfold width; omega))
    have hb : y.num.natAbs * x.den < 2 ^ (x.width + y.width) :=
      Nat.size_le.mp ((product_size _ _).trans (by unfold width; omega))
    omega
  · exact (product_size x.den y.den).trans (by unfold width; omega)

theorem signedScan_size (a b : ℤ) (hb : 0 < b) :
    (signedScan a b).1.natAbs.size ≤ a.natAbs.size ∧
    (signedScan a b).2.natAbs.size ≤ b.natAbs.size := by
  rw [signedScan_correct a b hb]
  obtain ⟨he, hl, hu⟩ := divRem_spec a b hb
  constructor <;> apply Nat.size_le_size
  · by_cases h : 0 ≤ (divRem a b).1
    · have : (divRem a b).1 ≤ a := by nlinarith
      omega
    · have : a ≤ (divRem a b).1 := by nlinarith
      omega
  · omega

def operands (x : ℤ × ℤ) : Cmd.Store := fun r =>
  if r = 1 then intBits x.1 else if r = 2 then intBits x.2 else []

/-- Two independent calls. Preparing the stores and joining outputs are excluded. -/
theorem Fraction.mul_calls (M : FastMultiply) :
    ∃ B : Budget, ∀ x y : Fraction, ∃ s t : ℕ,
      ((s : ℝ) + t ≤ B.soft (x.width + y.width + 4)) ∧
      Cmd.Runs M.program (operands (x.num, y.num)) s (M.output (x.num, y.num)) ∧
      Cmd.Runs M.program (operands (x.den, y.den)) t (M.output (x.den, y.den)) ∧
      M.output (x.num, y.num) 0 = intBits (x.mul y).num ∧
      M.output (x.den, y.den) 0 = intBits (x.mul y).den := by
  obtain ⟨T, cost, runs⟩ := Cmd.affordable_iff.mp M.affordable
  obtain ⟨B, bound⟩ := cost.to_soft (by intro i; simp only [length_intBits]; omega)
  refine ⟨B.scale 2 (by norm_num), fun x y =>
    ⟨_, _, ?_, runs (x.num, y.num), runs (x.den, y.den), M.correct _, ?_⟩⟩
  · rw [Budget.soft_scale, two_mul]
    apply add_le_add
    · exact (bound _).trans (B.soft_mono (by simp only [length_intBits, width]; omega))
    · exact (bound _).trans (B.soft_mono (by simp only [length_intBits, Int.natAbs_natCast, width]; omega))
  · rw [M.correct]
    simp [Fraction.mul]

/-- Fixed point Newton iteration. S is a power of two in the caller.
Try rounding up when this still gives a lower reciprocal. -/
def refineInv (b S x : ℤ) : ℤ :=
  let y := (x * (2*S - b*x)) / S
  if b*(y+1) ≤ S then y+1 else y

theorem refine_error (b S x : ℤ) (hb : 0 < b) (hs : 0 < S) :
    0 ≤ S - b * refineInv b S x ∧
    (S - b * refineInv b S x < b ∨
      (S - b * refineInv b S x)*S ≤ (S-b*x)^2) := by
  let y := (x * (2*S - b*x)) / S
  have h : S*y ≤ x*(2*S-b*x) ∧ x*(2*S-b*x) < S*(y+1) :=
    floor_bounds _ _ hs
  have hy : refineInv b S x = if b*(y+1) ≤ S then y+1 else y := rfl
  rw [hy]
  split
  · exact ⟨by omega, Or.inr (by nlinarith only [mul_le_mul_of_nonneg_left h.2.le hb.le])⟩
  · have hn : 0 ≤ (S-b*y)*S := by
      nlinarith only [sq_nonneg (S-b*x), mul_le_mul_of_nonneg_left h.1 hb.le]
    exact ⟨nonneg_of_mul_nonneg_left hn hs, Or.inl (by nlinarith)⟩

def invIter (b S seed : ℤ) : ℕ → ℤ
  | 0 => seed
  | k+1 => refineInv b S (invIter b S seed k)

theorem inv_error (b S seed : ℤ) (hb : 0 < b) (hs : 0 < S)
    (hbs : b ≤ S) (h0 : 0 ≤ S-b*seed) (h1 : (S-b*seed)*2 ≤ S) (k : ℕ) :
    let e := S-b*invIter b S seed k
    0 ≤ e ∧ (e < b ∨ e * 2^(2^k : ℕ) ≤ S) := by
  induction k with
  | zero => exact ⟨h0, Or.inr (by simpa [invIter] using h1)⟩
  | succ k ih =>
    let e := S-b*invIter b S seed k
    let f := S-b*invIter b S seed (k+1)
    have step : 0 ≤ f ∧ (f < b ∨ f*S ≤ e^2) := refine_error _ _ _ hb hs
    refine ⟨step.1, ?_⟩
    rcases step.2 with h | h
    · exact Or.inl h
    obtain ⟨he, ha | ha⟩ := ih
    · left
      change f < b
      have heS : e ≤ S := by
        exact ha.le.trans hbs
      nlinarith [mul_le_mul_of_nonneg_left heS he]
    · right
      rw [pow_succ 2 k, pow_mul]
      apply le_of_mul_le_mul_right _ hs
      have hh := pow_le_pow_left₀ (mul_nonneg he (by positivity)) ha 2
      rw [mul_pow] at hh
      change f * _ * S ≤ _
      nlinarith only [hh, mul_le_mul_of_nonneg_right h (sq_nonneg ((2:ℤ)^(2^k : ℕ)))]


def finish (a b S x : ℤ) : ℤ × ℤ :=
  let q := (a*x)/S
  let r := a-b*q
  if r < b then (q,r) else (q+1,r-b)

theorem finish_correct (a b S x : ℤ) (ha : 0 ≤ a) (hb : 0 < b)
    (has : a < S) (lo : 0 ≤ S-b*x) (hi : S-b*x ≤ b) :
    finish a b S x = divRem a b := by
  have hs : 0 < S := by omega
  let q := (a*x)/S
  have h : S*q ≤ a*x ∧ a*x < S*(q+1) := floor_bounds _ _ hs
  have hl : 0 ≤ a-b*q := by
    apply nonneg_of_mul_nonneg_left _ hs
    nlinarith only [mul_nonneg ha lo, mul_le_mul_of_nonneg_left h.1 hb.le]
  have hu : a-b*q < 2*b := by
    apply lt_of_mul_lt_mul_right _ hs.le
    nlinarith only [mul_le_mul_of_nonneg_left hi ha, mul_lt_mul_of_pos_left h.2 hb,
      mul_lt_mul_of_pos_left has hb]
  change (if a-b*q < b then (q,a-b*q) else (q+1,a-b*q-b)) = _
  split <;> symm <;> apply quotient_unique _ _ _ _ hb <;> first | omega | ring


def newtonDiv (a b : ℕ) : ℤ × ℤ :=
  let n := a.size + b.size
  finish a b (2^n) (invIter b (2^n) (2^a.size) n.size)

theorem newtonDiv_correct (a b : ℕ) (hb : 0 < b) :
    newtonDiv a b = divRem a b := by
  let n := a.size + b.size
  let S := (2:ℤ)^n
  have hp : 0 < (b:ℤ) := by omega
  have hs : 0 < S := by unfold S; positivity
  have ha : (a:ℤ) < S := by
    unfold S
    exact_mod_cast (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (show a.size ≤ n by unfold n; omega))
  have hbs : (b:ℤ) ≤ S := by
    unfold S
    exact_mod_cast (Nat.lt_size_self b).le.trans (Nat.pow_le_pow_right (by decide) (show b.size ≤ n by unfold n; omega))
  have hlow : 2^b.size ≤ b*2 := by
    have ht := Nat.size_pos.mpr hb
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [hk, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.lt_size.mp (by omega))
  have hseed : 0 ≤ S-b*2^a.size := by
    rw [sub_nonneg]
    unfold S n
    rw [add_comm, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_size_self b).le) (by positivity)
  have hh : (S-b*2^a.size)*2 ≤ S := by
    have h : (2:ℤ)^b.size ≤ b*2 := by exact_mod_cast hlow
    unfold S n
    rw [pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 2^a.size by positivity)]
  obtain ⟨lo,hi⟩ := inv_error _ _ _ hp hs hbs hseed hh n.size
  apply finish_correct _ _ _ _ (by positivity) hp ha lo
  rcases hi with h | h
  · exact h.le
  · have hd : S < (2:ℤ)^(2^n.size : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_size_self n)
    exact le_trans (le_of_not_gt (fun hpos => by
      have ht := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ S-b*invIter b S (2^a.size) n.size by omega)
        (show (0:ℤ) ≤ 2^(2^n.size : ℕ) by positivity)
      linarith)) hp.le

def signedNewton (a : ℤ) (b : ℕ) : ℤ × ℤ :=
  let p := newtonDiv a.natAbs b
  if a < 0 then
    if p.2 = 0 then (-p.1, 0) else (-p.1 - 1, b - p.2)
  else p

theorem signedNewton_correct (a : ℤ) (b : ℕ) (hb : 0 < b) :
    signedNewton a b = divRem a b := by
  have hp : 0 < (b:ℤ) := by omega
  obtain ⟨he,hl,hu⟩ := scan_spec b hp (natBits a.natAbs)
  rw [value_natBits] at he
  have h := quotient_unique _ _ _ _ hp he hl hu
  unfold signedNewton
  rw [newtonDiv_correct _ _ hb, h]
  exact signedScan_correct a b hp

theorem signedNewton_size (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (signedNewton a b).1.natAbs.size ≤ a.natAbs.size ∧
    (signedNewton a b).2.natAbs.size ≤ b.size := by
  rw [signedNewton_correct _ _ hb, ← signedScan_correct a b (by omega)]
  simpa using signedScan_size a b (by omega)


/-- Three products per update, with the trial product reused for the test. -/
def stage (b S x : ℤ) : List (ℤ × ℤ) :=
  let t := 2*S-b*x
  [(b,x), (x,t), (b,x*t/S+1)]

def calls (a b : ℕ) : List (ℤ × ℤ) :=
  let n := a.size + b.size
  let S := (2:ℤ)^n
  let x := invIter b S (2^a.size)
  (List.range n.size).flatMap (fun i => stage b S (x i)) ++
    [((a:ℤ),x n.size), ((b:ℤ),a*x n.size/S)]

theorem calls_length (a b : ℕ) :
    (calls a b).length = 3*(a.size+b.size).size+2 := by
  simp [calls, List.length_flatMap, stage, mul_comm]

theorem inv_range (b S seed : ℤ) (hb : 0 < b) (hs : 0 < S)
    (hz : 0 ≤ seed) (h : b*seed ≤ S) (i : ℕ) :
    0 ≤ invIter b S seed i ∧ b * invIter b S seed i ≤ S := by
  induction i with
  | zero => exact ⟨hz,h⟩
  | succ i ih =>
    rw [invIter]
    refine ⟨?_, sub_nonneg.mp (refine_error b S _ hb hs).1⟩
    have ht := Int.ediv_nonneg (mul_nonneg ih.1
      (show 0 ≤ 2*S-b*invIter b S seed i by omega)) hs.le
    unfold refineInv
    dsimp only
    split <;> omega

def smallPair (S : ℤ) (p : ℤ × ℤ) : Prop :=
  (0 ≤ p.1 ∧ p.1 ≤ 2*S) ∧ (0 ≤ p.2 ∧ p.2 ≤ 2*S)

theorem calls_range (a b : ℕ) (hb : 0 < b) :
    ∀ p ∈ calls a b, smallPair (2^(a.size+b.size)) p := by
  let n := a.size+b.size
  let S := (2:ℤ)^n
  let x := invIter b S (2^a.size)
  have hp : 0 < (b:ℤ) := by omega
  have hs : 0 < S := by unfold S; positivity
  have ha : (a:ℤ) < S := by
    unfold S
    exact_mod_cast (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide)
      (show a.size ≤ n by unfold n; omega))
  have hseed : (b:ℤ)*2^a.size ≤ S := by
    unfold S n
    rw [add_comm, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_size_self b).le) (by positivity)
  have hbs : (b:ℤ) ≤ S := by
    nlinarith [show (1:ℤ) ≤ 2^a.size by exact one_le_pow₀ (by norm_num)]
  have hx (i) : 0 ≤ x i ∧ b*x i ≤ S := inv_range _ _ _ hp hs (by positivity) hseed i
  have hxs (i) : x i ≤ S := by nlinarith [(hx i).1,(hx i).2]
  intro p h
  change smallPair S p
  change p ∈ (List.range n.size).flatMap (fun i => stage b S (x i)) ++
    [((a:ℤ),x n.size), ((b:ℤ),a*x n.size/S)] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨hz,hu⟩ := hx i
    have hxi := hxs i
    have ht : 0 ≤ 2*S-b*x i ∧ 2*S-b*x i ≤ 2*S := by
      have := mul_nonneg hp.le hz
      omega
    have hy := Int.ediv_nonneg (mul_nonneg hz ht.1) hs.le
    have hy' : x i*(2*S-b*x i)/S ≤ S := by
      apply le_of_mul_le_mul_right _ hs
      have hf := (floor_bounds (x i*(2*S-b*x i)) S hs).1
      unfold floorDiv at hf
      nlinarith [sq_nonneg (S-x i),
        mul_le_mul_of_nonneg_right (show x i ≤ b*x i by nlinarith) hz]
    simp only [stage, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> unfold smallPair <;> dsimp <;> omega
  · have hz := (hx n.size).1
    have hu := hxs n.size
    have hq := Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg a) hz) hs.le
    have hq' : a*x n.size/S ≤ S := by
      have hf := (floor_bounds (a*x n.size) S hs).1
      unfold floorDiv at hf
      apply le_of_mul_le_mul_right _ hs
      nlinarith [mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg a)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> unfold smallPair <;> dsimp <;> omega


theorem small_length {n : ℕ} {z : ℤ} (h : 0 ≤ z ∧ z ≤ 2*2^n) :
    (intBits z).length ≤ n+3 := by
  have hz : z.natAbs ≤ 2*2^n := by
    have : (z.natAbs:ℤ) ≤ 2*2^n := by omega
    exact_mod_cast this
  have hl : z.natAbs.size ≤ n+2 := by
    rw [Nat.size_le, pow_add]
    have : 0 < (2:ℕ)^n := by positivity
    norm_num
    omega
  rw [length_intBits]
  omega

theorem rounds_log (n : ℕ) :
    (3*(n.size:ℝ)+2) ≤ (3/Real.log 2+5)*Real.log (2+↑(2*n+6 : ℕ)) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := one_le_log (n := 2*n+6) (by omega)
  have ht : ((n.size:ℝ)-1)*Real.log 2 ≤ Real.log (2+↑(2*n+6 : ℕ)) := by
    cases he : n.size with
    | zero => rw [Nat.cast_zero]; linarith
    | succ k =>
      have hk : 2^k ≤ n := Nat.lt_size.mp (by omega)
      have h : (2:ℝ)^k ≤ 2+↑(2*n+6 : ℕ) := by
        exact_mod_cast (show 2^k ≤ 2+(2*n+6) by omega)
      have := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at this
      simpa using this
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl hp.le]

theorem sum_calls (T : ℤ × ℤ → ℕ) (B : Budget)
    (bound : ∀ p, (T p:ℝ) ≤ B.soft ((intBits p.1).length + (intBits p.2).length)) :
    ∃ D : Budget, ∀ a b : ℕ, 0 < b →
      ((calls a b).map (fun p => (T p : ℝ))).sum ≤ D.soft (2*(a.size+b.size)+6) := by
  let c := 3/Real.log 2+5
  have hc : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  refine ⟨⟨c*B.factor, mul_pos hc B.positive, B.degree+1⟩,
    ?_⟩
  intro a b hb
  let n := a.size+b.size
  let m := 2*n+6
  have ht (p) (h : p ∈ calls a b) : (T p:ℝ) ≤ B.soft m := by
    obtain ⟨hx,hy⟩ := calls_range a b hb p h
    apply (bound p).trans
    apply B.soft_mono
    have := small_length hx
    have := small_length hy
    unfold m n
    omega
  calc
    _ ≤ ((calls a b).map (fun _ => B.soft m)).sum :=
      List.sum_le_sum ht
    _ = (3*(n.size:ℝ)+2)*B.soft m := by
      simp [List.map_const', calls_length, n]
    _ ≤ (c*Real.log (2+m))*B.soft m :=
      mul_le_mul_of_nonneg_right (rounds_log n) (B.soft_nonneg m)
    _ = _ := by simp only [Budget.soft, pow_succ, m, n]; ring


/-- Total for isolated multiplication executions, excluding stack transfers. -/
theorem newton_mul_cost (M : FastMultiply) :
    ∃ (T : ℤ × ℤ → ℕ) (B : Budget),
      (∀ p, Cmd.Runs M.program (operands p) (T p) (M.output p) ∧
        M.output p 0 = intBits (p.1*p.2)) ∧
      ∀ a b : ℕ, 0 < b →
        ((calls a b).map (fun p => (T p : ℝ))).sum ≤ B.soft (2*(a.size+b.size)+6) := by
  obtain ⟨T, cost, runs⟩ := Cmd.affordable_iff.mp M.affordable
  obtain ⟨B, bound⟩ := cost.to_soft (by intro i; simp only [length_intBits]; omega)
  obtain ⟨D, hd⟩ := sum_calls T B bound
  exact ⟨T,D,fun p => ⟨runs p,M.correct p⟩,hd⟩

/-- Upper bound on every register written by a fixed command. -/
def lastWrite : Cmd → ℕ
  | .skip | .propose => 0
  | .push r _ | .pop r | .readBit r => r
  | .seq c d => max (lastWrite c) (lastWrite d)
  | .branch _ e z o => max (lastWrite e) (max (lastWrite z) (lastWrite o))
  | .loop _ c => lastWrite c

theorem outside {c : Cmd} {σ τ : Cmd.Store} {u : List Bool} {n p r : ℕ}
    (h : Cmd.Exec c σ u n p τ) (hr : lastWrite c < r) : τ r = σ r := by
  induction h with
  | skip | propose | done => rfl
  | push | pop | readBit =>
    simp only [lastWrite] at hr
    exact Function.update_of_ne (Ne.symm hr.ne) _ _
  | seq _ _ i j =>
    simp only [lastWrite] at hr
    exact (j (by omega)).trans (i (by omega))
  | @branch a e z o s _ _ _ _ _ ih =>
    apply ih
    simp only [lastWrite] at hr
    unfold Cmd.select
    split <;> omega
  | again _ _ _ i j => exact (j hr).trans (i hr)

def eraseWork : ℕ → Cmd
  | 0 => .skip
  | k+1 => eraseWork k ;; Cmd.clear (k+1)

def erased (σ : Cmd.Store) (k : ℕ) : Cmd.Store :=
  fun r => if r = 0 ∨ k < r then σ r else []

theorem erase_runs (σ : Cmd.Store) (k L : ℕ) (h : ∀ r, (σ r).length ≤ L) :
    Cmd.Runs (eraseWork k) σ (k*(2*L+1)) (erased σ k) := by
  induction k with
  | zero =>
    have he : erased σ 0 = σ := by
      funext r
      unfold erased
      split <;> first | rfl | omega
    rw [he, zero_mul]
    exact Cmd.Runs.skip
  | succ k ih =>
    have ht : erased σ k (k+1) = σ (k+1) := by simp [erased]
    apply ((ih.seq (Cmd.clear_runs (k+1) (erased σ k))).mono ?_).congr
    · funext r
      by_cases he : r = k+1
      · subst r; simp [erased]
      rw [Function.update_of_ne he]
      unfold erased
      split <;> split <;> first | rfl | omega
    · rw [ht, Nat.succ_mul k]
      have := h (k+1)
      omega

def resultStore (p : ℤ × ℤ) : Cmd.Store :=
  fun r => if r = 0 then intBits (p.1*p.2) else []

def argLength (p : ℤ × ℤ) := (intBits p.1).length + (intBits p.2).length

def FastMultiply.cleanProgram (M : FastMultiply) :=
  M.program ;; eraseWork (max 2 (lastWrite M.program))

theorem FastMultiply.clean_runs (M : FastMultiply) (p : ℤ × ℤ) (T : ℕ)
    (h : Cmd.Runs M.program (operands p) T (M.output p)) :
    Cmd.Runs M.cleanProgram (operands p)
      (T + max 2 (lastWrite M.program)*(2*(argLength p+T)+1)) (resultStore p) := by
  have hl (r) : (M.output p r).length ≤ argLength p+T := by
    apply (h.length_le r).trans
    unfold operands argLength
    split <;> simp
    split_ifs <;> simp
  apply (h.seq (erase_runs _ _ _ hl)).congr
  funext r
  by_cases hr : r = 0
  · subst r; simp [erased, resultStore, M.correct]
  simp only [erased, resultStore, hr, false_or, ite_false]
  split
  · obtain ⟨_,_,he⟩ := h
    rw [outside he (by omega)]
    simp [operands, show r ≠ 1 by omega, show r ≠ 2 by omega]
  · rfl


theorem FastMultiply.clean_affordable (M : FastMultiply) :
    Cmd.Affordable M.cleanProgram argLength (fun _ => 1) operands resultStore := by
  obtain ⟨T, cost, runs⟩ := Cmd.affordable_iff.mp M.affordable
  let k := max 2 (lastWrite M.program)
  apply Cmd.affordable_iff.mpr
  refine ⟨fun p => T p + k*(2*(argLength p+T p)+1), ?_, fun p => M.clean_runs p _ (runs p)⟩
  have hv : ∀ _ : ℤ × ℤ, 1 ≤ (1:ℕ) := fun _ => le_rfl
  have hL : PolySoft argLength (fun _ => 1) (fun p => (argLength p:ℝ)) :=
    PolySoft.of_le PolySoft.size (fun i => by simp)
  have hT : PolySoft argLength (fun _ => 1) (fun p => (T p:ℝ)) := cost
  have hc := PolySoft.add hv hL hT
  have hd := PolySoft.add hv (PolySoft.add hv hc hc) (PolySoft.const hv 1)
  have he := PolySoft.mul_poly (K := fun _ => (k:ℝ)) k 0 (fun i => by simp) hd
  apply (PolySoft.add hv hT he).of_le
  intro i
  push_cast
  exact le_of_eq (by ring)

/-- The same contract with all non-output stacks empty on return. -/
def FastMultiply.clean (M : FastMultiply) : FastMultiply :=
  ⟨M.cleanProgram, resultStore, fun _ => rfl, M.clean_affordable⟩

theorem clean_newton_cost (M : FastMultiply) :
    ∃ (T : ℤ × ℤ → ℕ) (B : Budget),
      (∀ p, Cmd.Runs M.cleanProgram (operands p) (T p) (resultStore p)) ∧
      ∀ a b : ℕ, 0 < b →
        ((calls a b).map (fun p => (T p : ℝ))).sum ≤ B.soft (2*(a.size+b.size)+6) := by
  obtain ⟨T,B,h,c⟩ := newton_mul_cost M.clean
  exact ⟨T,B,fun p => (h p).1,c⟩


/-- Keep caller registers below d. The product replaces the empty stack d. -/
def FastMultiply.call (M : FastMultiply) (i j d : ℕ) : Cmd :=
  (Cmd.copy i (d+1) d ;; Cmd.copy j (d+2) d) ;;
    M.cleanProgram.rename (fun r => d+r)

theorem graft_block (d : ℕ) (σ τ : Cmd.Store) (r : ℕ) :
    Cmd.graft (fun t => d+t) τ σ r = if r < d then σ r else τ (r-d) := by
  by_cases h : r < d
  · simp only [h, ite_true]
    exact Function.extend_apply' _ _ _ (by rintro ⟨t,ht⟩; omega)
  · simp only [h, ite_false]
    have hf : Function.Injective (fun t : ℕ => d+t) := fun _ _ => Nat.add_left_cancel
    have he := Cmd.graft_apply hf τ σ (r-d)
    simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using he

def wordCall (op : Cmd) (i j d : ℕ) : Cmd :=
  (Cmd.copy i (d+1) d ;; Cmd.copy j (d+2) d) ;; op.rename (fun r => d+r)

def wordResult (w : List Bool) : Cmd.Store := fun r => if r = 0 then w else []

theorem wordCall_runs (op : Cmd) (w : List Bool) (p : ℤ × ℤ) (T : ℕ)
    (h : Cmd.Runs op (operands p) T (wordResult w))
    (σ : Cmd.Store) (i j d : ℕ) (hi : i < d) (hj : j < d)
    (hx : σ i = intBits p.1) (hy : σ j = intBits p.2)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (wordCall op i j d) σ (9*argLength p+4+T)
      (Function.update σ d w) := by
  have h1 := Cmd.copy_runs (a := i) (b := d+1) (t := d)
    (by omega) (by omega) (by omega) σ (hz d le_rfl)
  let s := Function.update σ (d+1) (σ i ++ σ (d+1))
  have hd : s d = [] := by simp [s, hz d le_rfl]
  have h2 := Cmd.copy_runs (a := j) (b := d+2) (t := d)
    (by omega) (by omega) (by omega) s hd
  have hj' : s j = intBits p.2 := by
    rw [show s j = σ j from Function.update_of_ne (by omega) _ _, hy]
  have ht : s (d+2) = [] := by
    rw [show s (d+2) = σ (d+2) from Function.update_of_ne (by omega) _ _, hz _ (by omega)]
  have pre : Cmd.Runs (Cmd.copy i (d+1) d ;; Cmd.copy j (d+2) d) σ
      (9*argLength p+4) (Cmd.graft (fun r => d+r) (operands p) σ) := by
    apply ((h1.seq h2).mono ?_).congr
    · funext r
      rw [graft_block, hj', ht, List.append_nil]
      by_cases he : r = d+2
      · subst r; simp [operands]
      rw [Function.update_of_ne he]
      unfold s
      by_cases he' : r = d+1
      · subst r; simp [operands, hx, hz _ (show d ≤ d+1 by omega)]
      rw [Function.update_of_ne he']
      split
      · rfl
      · simp [operands, hz r (by omega), show r-d ≠ 1 by omega, show r-d ≠ 2 by omega]
    · rw [hx,hj']
      unfold argLength
      omega
  have hf : Function.Injective (fun t : ℕ => d+t) := fun _ _ => Nat.add_left_cancel
  apply (pre.seq (h.rename hf σ)).congr
  funext r
  rw [graft_block]
  by_cases he : r = d
  · subst r; simp [wordResult]
  rw [Function.update_of_ne he]
  split
  · rfl
  · simp [wordResult, show r-d ≠ 0 by omega, hz r (by omega)]


theorem FastMultiply.call_runs (M : FastMultiply) (p : ℤ × ℤ) (T : ℕ)
    (h : Cmd.Runs M.cleanProgram (operands p) T (resultStore p))
    (σ : Cmd.Store) (i j d : ℕ) (hi : i < d) (hj : j < d)
    (hx : σ i = intBits p.1) (hy : σ j = intBits p.2)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (M.call i j d) σ (9*argLength p+4+T)
      (Function.update σ d (intBits (p.1*p.2))) := by
  exact wordCall_runs _ _ p T h σ i j d hi hj hx hy hz

theorem arith_call (minus : Bool) (x y : ℤ) (σ : Cmd.Store) (i j d : ℕ)
    (hi : i < d) (hj : j < d) (hx : σ i = intBits x) (hy : σ j = intBits y)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (wordCall (Multiply.Stack.arithCmd minus) i j d) σ
      (235*argLength (x,y)+230)
      (Function.update σ d (intBits (if minus then x-y else x+y))) := by
  have h := Multiply.Stack.arithCmd_runs minus x y
  have he (l : List Bool) : Multiply.Stack.bank (l,[]) = wordResult l := by
    funext r
    match r with
    | 0 | 1 | 2 | _+3 => rfl
  rw [he] at h
  apply (wordCall_runs _ _ (x,y) _ h σ i j d hi hj hx hy hz).mono
  simp only [Multiply.Stack.width,argLength]
  omega

theorem copy_bound (T : ℤ × ℤ → ℕ) (D : Budget)
    (hd : ∀ p, (T p:ℝ) ≤ D.soft (argLength p)) (p : ℤ × ℤ) :
    ((9*argLength p+4+T p : ℕ):ℝ) ≤
      ((Budget.unit.scale 13 (by norm_num)).join D).soft (argLength p) := by
    apply le_trans _ (Budget.soft_add_le _ _ _)
    rw [Budget.soft_scale,Budget.soft_unit]
    have hl : 1 ≤ argLength p := by simp only [argLength,length_intBits]; omega
    have hl' : (1:ℝ) ≤ argLength p := by exact_mod_cast hl
    push_cast
    linarith [hd p]

theorem newton_call_cost (M : FastMultiply) :
    ∃ (T : ℤ × ℤ → ℕ) (B : Budget),
      (∀ (p : ℤ × ℤ) (σ : Cmd.Store) (i j d : ℕ), i < d → j < d → σ i = intBits p.1 → σ j = intBits p.2 →
        (∀ r, d ≤ r → σ r = []) →
        Cmd.Runs (M.call i j d) σ (T p) (Function.update σ d (intBits (p.1*p.2)))) ∧
      ∀ a b : ℕ, 0 < b →
        ((calls a b).map (fun p => (T p : ℝ))).sum ≤ B.soft (2*(a.size+b.size)+6) := by
  obtain ⟨T,cost,runs⟩ := Cmd.affordable_iff.mp M.clean_affordable
  obtain ⟨D,hd⟩ := cost.to_soft (by intro i; simp only [argLength,length_intBits]; omega)
  let U := fun p => 9*argLength p+4+T p
  have hu := copy_bound T D hd
  obtain ⟨B,hB⟩ := sum_calls U _ hu
  exact ⟨U,B,fun p => M.call_runs p _ (runs p),hB⟩


/-- Inputs 0,1 are numerators and 2,3 denominators. Products occupy 4,5. -/
def Fraction.mulCmd (M : FastMultiply) := M.call 0 1 4 ;; M.call 2 3 5

def Fraction.args (x y : Fraction) : Cmd.Store := fun r =>
  match r with
  | 0 => intBits x.num
  | 1 => intBits y.num
  | 2 => intBits x.den
  | 3 => intBits y.den
  | _ => []

def Fraction.products (x y : Fraction) : Cmd.Store :=
  Function.update (Function.update (x.args y) 4 (intBits (x.mul y).num)) 5
    (intBits (x.mul y).den)

theorem Fraction.mulCmd_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ x y : Fraction, ∃ T : ℕ,
      (T:ℝ) ≤ B.soft (x.width+y.width+4) ∧
      Cmd.Runs (mulCmd M) (x.args y) T (x.products y) := by
  obtain ⟨T,cost,runs⟩ := Cmd.affordable_iff.mp M.clean_affordable
  obtain ⟨D,hd⟩ := cost.to_soft (by intro i; simp only [argLength,length_intBits]; omega)
  let B := (Budget.unit.scale 13 (by norm_num)).join D
  have ht := copy_bound T D hd
  refine ⟨B.join B, ?_⟩
  intro x y
  have hz (r : ℕ) (h : 4 ≤ r) : x.args y r = [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    rfl
  have h1 := M.call_runs (x.num,y.num) _ (runs _) (x.args y) 0 1 4
    (by decide) (by decide) rfl rfl hz
  let s := Function.update (x.args y) 4 (intBits (x.num*y.num))
  have h2 := M.call_runs (x.den,y.den) _ (runs _) s 2 3 5
    (by decide) (by decide) rfl rfl (by
      intro r hr
      unfold s
      rw [Function.update_of_ne (by omega)]
      exact hz _ (by omega))
  refine ⟨_, ?_, (h1.seq h2).congr ?_⟩
  · rw [Nat.cast_add]
    apply le_trans _ (B.soft_add_le B _)
    apply add_le_add
    · apply (ht _).trans
      apply B.soft_mono
      simp only [argLength, length_intBits, width]
      omega
    · apply (ht _).trans
      apply B.soft_mono
      simp only [argLength, length_intBits, width, Int.natAbs_natCast]
      omega
  · simp [products, Fraction.mul, s]


/-- Magnitude truncation controlled by the length of a second stack. -/
def truncateLoop (r c : ℕ) : Cmd := .loop c (.pop c ;; .pop r)

theorem truncate_runs (r c : ℕ) (hne : r ≠ c) (σ : Cmd.Store) :
    Cmd.Runs (truncateLoop r c) σ (3*(σ c).length+1)
      (Function.update (Function.update σ c []) r ((σ r).drop (σ c).length)) := by
  generalize h : σ c = l
  induction l generalizing σ with
  | nil =>
    rw [List.length_nil, List.drop_zero, Nat.mul_zero, Nat.zero_add]
    have he : Function.update σ c [] = σ := by rw [← h, Function.update_eq_self]
    rw [he, Function.update_eq_self]
    exact Cmd.Runs.done h
  | cons x xs ih =>
    let τ := Function.update (Function.update σ c xs) r (σ r).tail
    have body : Cmd.Runs (.pop c ;; .pop r) σ 2 τ := by
      have ht := (Cmd.Runs.pop (σ := σ) (r := c)).seq (Cmd.Runs.pop (r := r))
      rw [h, List.tail_cons, Function.update_of_ne hne] at ht
      exact ht
    have sub := ih τ (by simp [τ,hne.symm])
    apply ((Cmd.Runs.again (by simp [h]) body sub).mono ?_).congr
    · funext i
      by_cases hi : i = r
      · subst i; simp [τ, List.drop_tail]
      by_cases hj : i = c
      · subst i; simp [hne.symm]
      simp [τ,hi,hj]
    · simp only [List.length_cons]; omega

def padZero (r : ℕ) : Cmd := .branch r (.push r false) .skip .skip

theorem pad_runs (r : ℕ) (σ : Cmd.Store) :
    Cmd.Runs (padZero r) σ 2
      (Function.update σ r (if σ r = [] then [false] else σ r)) := by
  apply Cmd.Runs.branch (T := 1)
  cases h : σ r with
  | nil =>
    have hp := Cmd.Runs.push (σ := σ) (r := r) (a := false)
    rw [h] at hp
    exact hp
  | cons b bs =>
    simp only [List.cons_ne_nil, ite_false]
    rw [← h, Function.update_eq_self]
    cases b <;> rw [h] <;> exact Cmd.Runs.skip.mono (by decide)

theorem drop_bits (a k : ℕ) : a.bits.drop k = (a / 2^k).bits := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← ih, ← Nat.div2_val,
      Nat.div2_bits_eq_tail, List.drop_tail]

theorem padded_drop (a k : ℕ) :
    (if (natBits a).drop k = [] then [false] else (natBits a).drop k) =
      natBits (a / 2^k) := by
  by_cases ha : a = 0
  · subst a; cases k <;> simp [natBits]
  rw [show natBits a = a.bits by simp [natBits,ha], drop_bits]
  generalize a / 2^k = q
  by_cases hq : q = 0
  · simp [hq,natBits]
  have hn : q.bits ≠ [] := by
    intro h
    have := value_bits q
    rw [h] at this
    exact hq this.symm
  simp [natBits,hq,hn]


def shiftCmd (r c : ℕ) : Cmd :=
  .pop r ;; truncateLoop r c ;; padZero r ;; .push r false

theorem shift_runs (r c : ℕ) (hne : r ≠ c) (σ : Cmd.Store) (a : ℕ)
    (ha : σ r = intBits a) :
    Cmd.Runs (shiftCmd r c) σ (3*(σ c).length+5)
      (Function.update (Function.update σ c []) r (intBits ((a:ℤ)/2^(σ c).length))) := by
  have ht := (Cmd.Runs.pop (σ := σ) (r := r)).seq
    ((truncate_runs r c hne _).seq
      ((pad_runs r _).seq (Cmd.Runs.push (r := r) (a := false))))
  rw [Function.update_of_ne hne.symm] at ht
  apply (ht.mono ?_).congr
  · funext i
    by_cases hi : i = r
    · subst i
      have he : (σ r).tail = natBits a := by simp [ha,intBits]
      have hc : (a:ℤ)/2^(σ c).length = ↑(a/2^(σ c).length) := by
        rw [Int.natCast_ediv, Nat.cast_pow]; norm_num
      simp only [Function.update_self, he, padded_drop, hc]
      exact (show ∀ z : ℕ, false :: natBits z = intBits z by intro z; simp [intBits]) _
    by_cases hj : i = c
    · subst i; simp [hne.symm]
    simp [hi,hj]
  · omega


/-- Copy the precision counter so later fixed-point operations can reuse it. -/
def scaledCall (M : FastMultiply) (i j c d : ℕ) : Cmd :=
  M.call i j d ;; Cmd.copy c (d+1) (d+2) ;; shiftCmd d (d+1)

theorem scaled_runs (M : FastMultiply) (p : ℤ × ℤ) (hp : 0 ≤ p.1*p.2)
    (T : ℕ) (h : Cmd.Runs M.cleanProgram (operands p) T (resultStore p))
    (σ : Cmd.Store) (i j c d : ℕ) (hi : i < d) (hj : j < d) (hc : c < d)
    (hx : σ i = intBits p.1) (hy : σ j = intBits p.2)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (scaledCall M i j c d) σ (9*argLength p+4+T+12*(σ c).length+7)
      (Function.update σ d (intBits (p.1*p.2/2^(σ c).length))) := by
  let τ := Function.update σ d (intBits (p.1*p.2))
  have ht (r) (hr : d < r) : τ r = [] := by
    unfold τ
    rw [Function.update_of_ne hr.ne', hz r hr.le]
  have htc : τ c = σ c := Function.update_of_ne hc.ne _ _
  have cp := Cmd.copy_runs (a := c) (b := d+1) (t := d+2) (by omega)
    (by omega) (by omega) τ (ht _ (by omega))
  rw [htc, ht _ (by omega), List.append_nil] at cp
  let υ := Function.update τ (d+1) (σ c)
  have hv : υ d = intBits ((p.1*p.2).toNat) := by simp [υ,τ,Int.toNat_of_nonneg hp]
  have sh := shift_runs d (d+1) (by omega) υ _ hv
  have hvc : υ (d+1) = σ c := Function.update_self _ _ _
  rw [hvc, Int.toNat_of_nonneg hp] at sh
  apply ((M.call_runs p T h σ i j d hi hj hx hy hz).seq (cp.seq sh)).mono (by omega) |>.congr
  unfold υ
  rw [Function.update_idem]
  have he : Function.update τ (d+1) [] = τ := by
    rw [← ht (d+1) (by omega), Function.update_eq_self]
  rw [he]
  unfold τ
  rw [Function.update_idem]


/-- One truncation per update and one for the candidate quotient. -/
theorem shift_total :
    ∃ B : Budget, ∀ n : ℕ,
      (((n.size+1)*(12*n+7) : ℕ) : ℝ) ≤ B.soft (2*n+6) := by
  let c := 3/Real.log 2+5
  have hc : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  refine ⟨⟨12*c, by positivity, 1⟩, ?_⟩
  intro n
  rw [Nat.cast_mul]
  have hl : ((n.size+1 : ℕ):ℝ) ≤ c * Real.log (2+↑(2*n+6 : ℕ)) := by
    apply le_trans _ (rounds_log n)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n.size]
  have hr : ((12*n+7 : ℕ):ℝ) ≤ 12*↑(2*n+6 : ℕ) := by
    exact_mod_cast (show 12*n+7 ≤ 12*(2*n+6) by omega)
  apply le_trans (mul_le_mul hl hr (by positivity) ((by positivity : (0:ℝ) ≤ ↑(n.size+1 : ℕ)).trans hl))
  simp only [Budget.soft, pow_one]
  exact le_of_eq (by ring)

theorem newton_products_shifts (M : FastMultiply) :
    ∃ (T : ℤ × ℤ → ℕ) (B : Budget),
      (∀ p, Cmd.Runs M.cleanProgram (operands p) (T p) (resultStore p)) ∧
      ∀ a b : ℕ, 0 < b →
        let n := a.size+b.size
        ((calls a b).map (fun p => ((9*argLength p+4+T p : ℕ):ℝ))).sum +
          (((n.size+1)*(12*n+7) : ℕ) : ℝ) ≤ B.soft (2*n+6) := by
  obtain ⟨T,cost,runs⟩ := Cmd.affordable_iff.mp M.clean_affordable
  obtain ⟨D,hd⟩ := cost.to_soft (by intro i; simp only [argLength,length_intBits]; omega)
  let U := fun p => 9*argLength p+4+T p
  have hu := copy_bound T D hd
  obtain ⟨B,hB⟩ := sum_calls U _ hu
  obtain ⟨C,hC⟩ := shift_total
  exact ⟨T,B.join C,runs,fun a b hb =>
    (add_le_add (hB a b hb) (hC _)).trans (B.soft_add_le C _)⟩


/-- Remove the single padding digit of zero, preserving even positive inputs. -/
def unpad (r : ℕ) : Cmd :=
  .branch r .skip (.pop r ;; .branch r .skip (.push r false) (.push r false)) .skip

theorem unpad_runs (σ : Cmd.Store) (r a : ℕ) (h : σ r = natBits a) :
    Cmd.Runs (unpad r) σ 4 (Function.update σ r a.bits) := by
  apply Cmd.Runs.branch (T := 3)
  rw [h]
  by_cases ha : a = 0
  · subst a
    have hp := Cmd.Runs.pop (σ := σ) (r := r)
    rw [h] at hp
    exact (hp.seq (Cmd.Runs.branch (T := 1) (by
      simp [Cmd.select,natBits]
      exact Cmd.Runs.skip.mono (by decide)))).mono le_rfl
  simp only [natBits,ha,ite_false] at h ⊢
  rw [← h, Function.update_eq_self]
  have hv : value (σ r) ≠ 0 := by rw [h,value_bits]; exact ha
  cases he : σ r with
  | nil => exact Cmd.Runs.skip.mono (by decide)
  | cons b bs =>
    cases b with
    | true => exact Cmd.Runs.skip.mono (by decide)
    | false =>
      have hp := Cmd.Runs.pop (σ := σ) (r := r)
      rw [he,List.tail_cons] at hp
      apply hp.seq (T := 2)
      apply Cmd.Runs.branch (T := 1)
      rw [Function.update_self]
      have hu := Cmd.Runs.push (σ := Function.update σ r bs) (r := r) (a := false)
      rw [Function.update_self, Function.update_idem, ← he, Function.update_eq_self] at hu
      cases bs with
      | nil => exact (hv (by rw [he]; rfl)).elim
      | cons b bs => cases b <;> exact hu

theorem pow_word (k : ℕ) :
    intBits ((2:ℤ)^k) = false :: (List.replicate k false ++ [true]) := by
  have h : ((2:ℕ)^k).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', show 2*2^k = Nat.bit false (2^k) by simp [Nat.bit],
        Nat.bits_append_bit _ _ (by intro h; exact (ne_of_gt (by positivity) h).elim),
        ih,List.replicate_succ]
      rfl
  have hp : ¬ (2:ℤ)^k < 0 := not_lt.mpr (by positivity)
  simp [intBits, hp, Int.natAbs_pow, natBits, h]

def zeroLoop (c r : ℕ) : Cmd := .loop c (.pop c ;; .push r false)

theorem zero_runs (σ : Cmd.Store) (c r : ℕ) (hne : r ≠ c) :
    Cmd.Runs (zeroLoop c r) σ (3*(σ c).length+1)
      (Function.update (Function.update σ c []) r
        (List.replicate (σ c).length false ++ σ r)) := by
  generalize h : σ c = xs
  induction xs generalizing σ with
  | nil =>
    have he : Function.update σ c [] = σ := by rw [← h, Function.update_eq_self]
    simp only [List.length_nil,List.replicate_zero,List.nil_append,he,
      Function.update_eq_self,Nat.mul_zero,Nat.zero_add]
    exact Cmd.Runs.done h
  | cons b bs ih =>
    have body := (Cmd.Runs.pop (σ := σ) (r := c)).seq (Cmd.Runs.push (r := r) (a := false))
    rw [h,List.tail_cons,Function.update_of_ne hne] at body
    have sub := ih (Function.update (Function.update σ c bs) r (false :: σ r))
      (by simp [hne.symm])
    apply ((Cmd.Runs.again (by simp [h]) body sub).mono ?_).congr
    · funext i
      by_cases hi : i = r
      · subst i
        simp only [Function.update_self,List.length_cons]
        rw [List.replicate_succ',List.append_assoc]
        rfl
      by_cases hj : i = c
      · subst i; simp [hne.symm]
      simp [hi,hj]
    · simp only [List.length_cons]; omega


/-- The counter is preserved, the temporary stack is empty on return. -/
def makePower (c r t : ℕ) : Cmd :=
  Cmd.copy c t r ;; .push r true ;; zeroLoop t r ;; .push r false

theorem power_runs (σ : Cmd.Store) (c r t : ℕ)
    (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t)
    (hr : σ r = []) (ht : σ t = []) :
    Cmd.Runs (makePower c r t) σ (12*(σ c).length+5)
      (Function.update σ r (intBits ((2:ℤ)^(σ c).length))) := by
  have cp := Cmd.copy_runs hct hcr hrt.symm σ hr
  rw [ht,List.append_nil] at cp
  have hu := cp.seq ((Cmd.Runs.push (r := r) (a := true)).seq
    ((zero_runs _ t r hrt).seq (Cmd.Runs.push (r := r) (a := false))))
  simp only [Function.update_of_ne hrt,Function.update_of_ne hrt.symm,
    Function.update_self,hr] at hu
  apply (hu.mono (by omega)).congr
  funext i
  by_cases hi : i = r
  · subst i; simp [pow_word]
  by_cases hj : i = t
  · subst i; simp [hrt.symm,ht]
  simp [hi,hj]

def startCount : Cmd := Cmd.copy 0 2 3 ;; .pop 2 ;; unpad 2

theorem start_runs (σ : Cmd.Store) (a : ℤ) (ha : σ 0 = intBits a)
    (h2 : σ 2 = []) (h3 : σ 3 = []) :
    Cmd.Runs startCount σ (9*(intBits a).length+7)
      (Function.update σ 2 a.natAbs.bits) := by
  have cp := Cmd.copy_runs (a := 0) (b := 2) (t := 3) (by decide)
    (by decide) (by decide) σ h3
  rw [ha,h2,List.append_nil] at cp
  have hp := Cmd.Runs.pop (σ := Function.update σ 2 (intBits a)) (r := 2)
  rw [Function.update_self,Function.update_idem] at hp
  have hu := cp.seq (hp.seq (unpad_runs _ 2 a.natAbs (by simp [intBits])))
  rw [Function.update_idem] at hu
  exact hu.mono (by omega)


def extendCount : Cmd := Cmd.copy 1 2 5 ;; .pop 2

theorem extend_runs (σ : Cmd.Store) (b : ℕ) (hb : 0 < b)
    (h1 : σ 1 = intBits b) (h5 : σ 5 = []) :
    Cmd.Runs extendCount σ (9*(intBits b).length+3)
      (Function.update σ 2 (b.bits ++ σ 2)) := by
  have cp := Cmd.copy_runs (a := 1) (b := 2) (t := 5) (by decide)
    (by decide) (by decide) σ h5
  rw [h1] at cp
  have hu := cp.seq (Cmd.Runs.pop (r := 2))
  rw [Function.update_self,Function.update_idem] at hu
  apply (hu.mono (by omega)).congr
  simp [intBits,natBits,hb.ne']

/-- Registers 0,1 hold the signed dividend and positive divisor.
2 holds the precision, 3 the initial inverse, 4 the scale, 5 is scratch. -/
def prepare : Cmd :=
  startCount ;; makePower 2 3 5 ;; extendCount ;; makePower 2 4 5

def prepared (σ : Cmd.Store) (a : ℤ) (b : ℕ) : Cmd.Store :=
  Function.update (Function.update (Function.update σ 2 (b.bits ++ a.natAbs.bits))
    3 (intBits ((2:ℤ)^a.natAbs.size))) 4 (intBits ((2:ℤ)^(a.natAbs.size+b.size)))

theorem prepare_runs (σ : Cmd.Store) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (ha : σ 0 = intBits a) (h1 : σ 1 = intBits b)
    (h2 : σ 2 = []) (h3 : σ 3 = []) (h4 : σ 4 = []) (h5 : σ 5 = []) :
    Cmd.Runs prepare σ (33*(a.natAbs.size+b.size)+47) (prepared σ a b) := by
  let s := Function.update σ 2 a.natAbs.bits
  have hseed := power_runs s 2 3 5 (by decide) (by decide) (by decide)
    (by simp [s,h3]) (by simp [s,h5])
  have hs : (s 2).length = a.natAbs.size := by simp [s,Nat.size_eq_bits_len]
  rw [hs] at hseed
  let t := Function.update s 3 (intBits ((2:ℤ)^a.natAbs.size))
  have he := extend_runs t b hb (by simp [t,s,h1]) (by simp [t,s,h5])
  let u := Function.update t 2 (b.bits ++ t 2)
  have hscale := power_runs u 2 4 5 (by decide) (by decide) (by decide)
    (by simp [u,t,s,h4]) (by simp [u,t,s,h5])
  have hu : (u 2).length = a.natAbs.size+b.size := by
    simp [u,t,s,Nat.size_eq_bits_len,add_comm]
  rw [hu] at hscale
  have h := (start_runs σ a ha h2 h3).seq (hseed.seq (he.seq hscale))
  apply (h.mono ?_).congr
  · funext r
    by_cases hr : r = 4
    · subst r; simp [prepared]
    by_cases hj : r = 3
    · subst r; simp [prepared,u,t]
    by_cases hi : r = 2
    · subst r; simp [prepared,u,t,s]
    simp [prepared,u,t,s,hr,hj,hi]
  · rw [length_intBits,length_intBits,Int.natAbs_natCast]
    have := Nat.size_pos.mpr hb
    omega


/-- Consume pairs, pushing one marker for every complete pair. -/
def halve (r t : ℕ) : Cmd :=
  let pair := Cmd.pop r ;; Cmd.push t false
  .loop r (.pop r ;; .branch r .skip pair pair)

theorem halve_runs (σ : Cmd.Store) (r t : ℕ) (hne : r ≠ t) :
    Cmd.Runs (halve r t) σ (5*(σ r).length+1)
      (Function.update (Function.update σ r []) t
        (List.replicate ((σ r).length/2) false ++ σ t)) := by
  generalize h : σ r = xs
  induction xs using List.twoStepInduction generalizing σ with
  | nil =>
    have he : Function.update σ r [] = σ := by rw [← h,Function.update_eq_self]
    simp [he]
    exact Cmd.Runs.done h
  | singleton b =>
    have hp := Cmd.Runs.pop (σ := σ) (r := r)
    rw [h,List.tail_cons] at hp
    have he : Function.update (Function.update σ r []) t (σ t) =
        Function.update σ r [] := by
      exact Function.update_eq_self_iff.mpr (by simp [hne.symm])
    simp only [List.length_singleton,show 1/2 = (0:ℕ) by decide,
      List.replicate_zero,List.nil_append,he]
    refine (Cmd.Runs.again (by simp [h]) (hp.seq (Cmd.Runs.branch (T := 0) ?_))
      (Cmd.Runs.done (by simp))).mono (by decide)
    simp [Cmd.select]
    exact Cmd.Runs.skip
  | cons_cons a b bs ih =>
    let τ := Function.update (Function.update σ r bs) t (false :: σ t)
    have hp := Cmd.Runs.pop (σ := σ) (r := r)
    rw [h,List.tail_cons] at hp
    have hpair := (Cmd.Runs.pop (σ := Function.update σ r (b::bs)) (r := r)).seq
      (Cmd.Runs.push (r := t) (a := false))
    rw [Function.update_self,List.tail_cons,Function.update_idem,
      Function.update_of_ne hne.symm] at hpair
    have sub := ih τ (by simp [τ,hne])
    refine (Cmd.Runs.again (by simp [h]) (hp.seq (Cmd.Runs.branch (T := 2) ?_))
      (sub.congr ?_)).mono ?_
    · rw [Function.update_self]
      cases b <;> exact hpair
    · funext i
      by_cases hi : i = t
      · subst i
        simp only [Function.update_self,τ,List.length_cons]
        rw [show (bs.length+1+1)/2 = bs.length/2+1 by omega,
          List.replicate_succ',List.append_assoc]
        rfl
      by_cases hj : i = r
      · subst i; simp [hne]
      simp [τ,hi,hj]
    · simp only [List.length_cons]; omega


def roundLoop : Cmd := .loop 5 (halve 5 6 ;; Cmd.drain 6 5 ;; .push 7 false)

theorem rounds_runs (n : ℕ) (σ : Cmd.Store) (hn : (σ 5).length = n)
    (ht : σ 6 = []) :
    Cmd.Runs roundLoop σ (22*n+1)
      (Function.update (Function.update σ 5 []) 7 (List.replicate n.size false ++ σ 7)) := by
  induction n using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz] at hn ⊢
      have he := List.length_eq_zero_iff.mp hn
      have hu : Function.update σ 5 [] = σ := by rw [← he,Function.update_eq_self]
      simp [hu]
      exact Cmd.Runs.done he
    have hsize : n.size = (n/2).size+1 := by
      have h := Nat.size_bit (b := n.bodd) (n := n.div2) (by rwa [Nat.bit_bodd_div2])
      rwa [Nat.bit_bodd_div2,Nat.div2_val] at h
    have hhalf := halve_runs σ 5 6 (by decide)
    rw [hn,ht,List.append_nil] at hhalf
    let τ := Function.update (Function.update σ 5 []) 6 (List.replicate (n/2) false)
    have hd := Cmd.drain_runs (a := 6) (b := 5) (by decide) τ
    have h6 : τ 6 = List.replicate (n/2) false := by simp [τ]
    have h5 : τ 5 = [] := by simp [τ]
    rw [h6,h5,List.length_replicate,List.reverse_replicate,List.append_nil] at hd
    let υ := Function.update (Function.update τ 6 []) 5 (List.replicate (n/2) false)
    have body := hhalf.seq (hd.seq (Cmd.Runs.push (r := 7) (a := false)))
    have sub := ih (n/2) (by omega) (Function.update υ 7 (false :: υ 7))
      (by simp [υ]) (by simp [υ])
    apply ((Cmd.Runs.again (by intro he; simp [he] at hn; omega) body sub).mono (by omega)).congr
    funext i
    by_cases hi : i = 7
    · subst i
      have he : υ 7 = σ 7 := by simp [υ,τ]
      simp only [Function.update_self,he,hsize,List.replicate_succ',List.append_assoc]
      rfl
    by_cases hj : i = 5
    · subst i; simp
    by_cases hk : i = 6
    · subst i; simp [υ,ht]
    simp [υ,τ,hi,hj,hk]


def initNewton : Cmd := prepare ;; Cmd.copy 2 5 6 ;; roundLoop

def initialized (σ : Cmd.Store) (a : ℤ) (b : ℕ) : Cmd.Store :=
  Function.update (prepared σ a b) 7 (List.replicate (a.natAbs.size+b.size).size false)

theorem initialize_runs (σ : Cmd.Store) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (ha : σ 0 = intBits a) (h1 : σ 1 = intBits b)
    (hz : ∀ r, 2 ≤ r → r ≤ 7 → σ r = []) :
    Cmd.Runs initNewton σ (64*(a.natAbs.size+b.size)+50) (initialized σ a b) := by
  let τ := prepared σ a b
  have hp := prepare_runs σ a b hb ha h1 (hz 2 (by decide) (by decide))
    (hz 3 (by decide) (by decide)) (hz 4 (by decide) (by decide)) (hz 5 (by decide) (by decide))
  have h5 : τ 5 = [] := by simp [τ,prepared,hz 5 (by decide) (by decide)]
  have h6 : τ 6 = [] := by simp [τ,prepared,hz 6 (by decide) (by decide)]
  have h7 : τ 7 = [] := by simp [τ,prepared,hz 7 (by decide) (by decide)]
  have h2 : (τ 2).length = a.natAbs.size+b.size := by
    simp [τ,prepared,Nat.size_eq_bits_len,add_comm]
  have cp := Cmd.copy_runs (a := 2) (b := 5) (t := 6) (by decide) (by decide) (by decide) τ h6
  rw [h5,List.append_nil,h2] at cp
  have hr := rounds_runs (a.natAbs.size+b.size) (Function.update τ 5 (τ 2))
    (by simp [h2]) (by simp [h6])
  apply ((hp.seq (cp.seq hr)).mono (by omega)).congr
  have he : Function.update τ 5 [] = τ := by rw [← h5, Function.update_eq_self]
  rw [Function.update_idem,he,Function.update_of_ne (by decide : (7:ℕ) ≠ 5),h7,List.append_nil]
  rfl


namespace Subtract

def low (xs : List Bool) := xs.headD false
def digit (x y b : Bool) := xor (xor x y) b
def borrow (x y b : Bool) := (!x && (y || b)) || (y && b)
def weight (b : Bool) : ℤ := if b then 1 else 0

theorem bit_spec (x y b : Bool) :
    weight x - weight y - weight b =
      weight (digit x y b) - 2 * weight (borrow x y b) := by
  cases x <;> cases y <;> cases b <;> decide

/-- k low digits followed by the outgoing borrow. -/
def diff : ℕ → List Bool → List Bool → Bool → List Bool × Bool
  | 0, _, _, b => ([],b)
  | k+1, xs, ys, b =>
    let p := diff k xs.tail ys.tail (borrow (low xs) (low ys) b)
    (digit (low xs) (low ys) b :: p.1,p.2)

theorem diff_length (k : ℕ) (xs ys : List Bool) (b : Bool) :
    (diff k xs ys b).1.length = k := by
  induction k generalizing xs ys b with
  | zero => rfl
  | succ k ih => simp [diff,ih]

theorem decompose (xs : List Bool) :
    (value xs : ℤ) = weight (low xs) + 2 * value xs.tail := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> simp [value,low,weight,Nat.bit]; ring

theorem diff_spec (k : ℕ) (xs ys : List Bool) (b : Bool)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    (value xs : ℤ) - value ys - weight b =
      (value (diff k xs ys b).1 : ℤ) - 2^k * weight (diff k xs ys b).2 := by
  induction k generalizing xs ys b with
  | zero =>
    simp at hx hy
    subst xs ys
    simp [diff,value]
  | succ k ih =>
    have h := ih xs.tail ys.tail (borrow (low xs) (low ys) b)
      (by simp; omega) (by simp; omega)
    rw [diff,pow_succ]
    dsimp only
    rw [decompose (_ :: _)]
    simp only [List.tail_cons, show ∀ a l, low (a :: l) = a from fun _ _ => rfl]
    linarith only [h,bit_spec (low xs) (low ys) b,decompose xs,decompose ys]

theorem value_bound (xs : List Bool) : (value xs : ℤ) < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [decompose,List.length_cons,pow_succ]
    have : weight (low (x::xs)) ≤ 1 := by unfold weight; split <;> decide
    simp only [List.tail_cons]
    omega

theorem compare_spec (k : ℕ) (xs ys : List Bool)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    (diff k xs ys false).2 = true ↔ value xs < value ys := by
  have h := diff_spec k xs ys false hx hy
  have hv := value_bound (diff k xs ys false).1
  rw [diff_length] at hv
  cases he : (diff k xs ys false).2 <;> rw [he] at h <;>
    simp [weight] at h ⊢ <;> omega

def readLow (r : ℕ) (f : Bool → Cmd) := Cmd.branch r (f false) (f false) (f true)

theorem read_runs (r : ℕ) (f : Bool → Cmd) (σ τ : Cmd.Store) (T : ℕ)
    (h : Cmd.Runs (f (low (σ r))) σ T τ) :
    Cmd.Runs (readLow r f) σ (T+1) τ := by
  apply Cmd.Runs.branch
  generalize σ r = xs at *
  cases xs with
  | nil => exact h
  | cons x xs => cases x <;> exact h

def body : Cmd :=
  readLow 0 fun x => readLow 1 fun y => readLow 2 fun b =>
    .pop 0 ;; .pop 1 ;; .pop 2 ;; .push 2 (borrow x y b) ;;
    .push 3 (digit x y b) ;; .pop 4

def state (xs ys : List Bool) (b : Bool) (out clock : List Bool) : Cmd.Store
  | 0 => xs
  | 1 => ys
  | 2 => [b]
  | 3 => out
  | 4 => clock
  | _ => []

theorem body_runs (xs ys : List Bool) (b : Bool) (out clock : List Bool) :
    Cmd.Runs body (state xs ys b out clock) 9
      (state xs.tail ys.tail (borrow (low xs) (low ys) b)
        (digit (low xs) (low ys) b :: out) clock.tail) := by
  apply read_runs
  apply read_runs
  apply read_runs
  apply (Cmd.Runs.pop.seq (Cmd.Runs.pop.seq (Cmd.Runs.pop.seq
    (Cmd.Runs.push.seq (Cmd.Runs.push.seq Cmd.Runs.pop))))).congr
  funext r
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => simp [state]


theorem loop_runs (xs ys : List Bool) (b : Bool) (out clock : List Bool)
    (hx : xs.length ≤ clock.length) (hy : ys.length ≤ clock.length) :
    Cmd.Runs (.loop 4 body) (state xs ys b out clock) (10*clock.length+1)
      (state [] [] (diff clock.length xs ys b).2
        ((diff clock.length xs ys b).1.reverse ++ out) []) := by
  induction clock generalizing xs ys b out with
  | nil =>
    simp at hx hy
    subst xs ys
    exact Cmd.Runs.done rfl
  | cons c cs ih =>
    have h := ih xs.tail ys.tail (borrow (low xs) (low ys) b)
      (digit (low xs) (low ys) b :: out)
      (by simp at hx ⊢; omega) (by simp at hy ⊢; omega)
    simp only [List.length_cons,diff,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact (Cmd.Runs.again (by simp [state]) (body_runs xs ys b out (c::cs)) h).mono
      (by omega)

/-- Copy both lengths into one counter. Empty operands read as zero. -/
def run : Cmd := Cmd.copy 0 4 5 ;; Cmd.copy 1 4 5 ;; .loop 4 body

def answer (xs ys : List Bool) := diff (xs.length+ys.length) xs ys false

theorem run_spec (xs ys : List Bool) :
    Cmd.Runs run (state xs ys false [] []) (19*(xs.length+ys.length)+5)
      (state [] [] (answer xs ys).2 (answer xs ys).1.reverse []) := by
  have cp (u : List Bool) (i : ℕ) (hi : i < 2) :
      Cmd.Runs (Cmd.copy i 4 5) (state xs ys false [] u)
        (9*((state xs ys false [] u) i).length+2)
        (state xs ys false [] ((state xs ys false [] u) i ++ u)) := by
    apply (Cmd.copy_runs (a := i) (b := 4) (t := 5) (by omega) (by omega)
      (by decide) (state xs ys false [] u) rfl).congr
    funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k+5 => simp [state]
  have h1 := cp [] 0 (by decide)
  have h2 := cp xs 1 (by decide)
  simp only [state,List.append_nil] at h1 h2
  have h := loop_runs xs ys false [] (ys ++ xs) (by simp) (by simp)
  rw [List.length_append,add_comm ys.length,List.append_nil] at h
  exact (h1.seq (h2.seq h)).mono (by omega)

theorem answer_lt (xs ys : List Bool) :
    (answer xs ys).2 = true ↔ value xs < value ys :=
  compare_spec _ _ _ (by omega) (by omega)

theorem answer_sub (xs ys : List Bool) (h : value ys ≤ value xs) :
    value (answer xs ys).1 = value xs - value ys := by
  have ht : (answer xs ys).2 = false := by
    exact Bool.eq_false_iff.mpr (fun ht => (not_lt_of_ge h) ((answer_lt xs ys).mp ht))
  have he := diff_spec (xs.length+ys.length) xs ys false (by omega) (by omega)
  unfold answer at *
  rw [ht] at he
  simp [weight] at he
  omega


/-- Restore little-endian order while skipping all high zeroes. -/
def restoreStep : Cmd :=
  .branch 3 .skip
    (.pop 3 ;; .branch 0 .skip (.push 0 false) (.push 0 false))
    (.pop 3 ;; .push 0 true)

theorem restore_step (a : ℕ) (b x : Bool) (xs : List Bool) :
    Cmd.Runs restoreStep (state a.bits [] b (x::xs) []) 4
      (state (Nat.bit x a).bits [] b xs []) := by
  let s := state a.bits [] b xs []
  have hp : Cmd.Runs (.pop 3) (state a.bits [] b (x::xs) []) 1 s := by
    apply Cmd.Runs.pop.congr
    funext r
    match r with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k+5 => simp [s,state]
  have hu : Cmd.Runs (.push 0 x) s 1 (state (x::a.bits) [] b xs []) := by
    apply Cmd.Runs.push.congr
    funext r
    match r with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k+5 => simp [s,state]
  apply Cmd.Runs.branch (T := 3)
  cases x with
  | true =>
    rw [Nat.bits_append_bit _ _ (fun _ => rfl)]
    exact (hp.seq hu).mono (by decide)
  | false =>
    apply hp.seq (T := 2)
    apply Cmd.Runs.branch (T := 1)
    by_cases ha : a = 0
    · subst a; exact Cmd.Runs.skip.mono (by decide)
    rw [Nat.bits_append_bit _ _ (by intro h; contradiction)]
    change Cmd.Runs (Cmd.select a.bits _ _ _) _ _ _
    cases he : a.bits with
    | nil => exact (ha (by have h := value_bits a; rw [he] at h; exact h.symm)).elim
    | cons y ys => rw [he] at hu; cases y <;> exact hu

theorem restore_runs (a : ℕ) (b : Bool) (xs : List Bool) :
    Cmd.Runs (.loop 3 restoreStep) (state a.bits [] b xs []) (5*xs.length+1)
      (state (xs.foldl (fun n x => Nat.bit x n) a).bits [] b [] []) := by
  induction xs generalizing a with
  | nil => exact Cmd.Runs.done rfl
  | cons x xs ih =>
    exact (Cmd.Runs.again (by simp [state]) (restore_step a b x xs)
      (ih (Nat.bit x a))).mono (by simp only [List.length_cons]; omega)

def subtractCmd : Cmd := run ;; .loop 3 restoreStep ;; padZero 0 ;; .push 0 false

theorem subtract_runs (xs ys : List Bool) (h : value ys ≤ value xs) :
    Cmd.Runs subtractCmd (state xs ys false [] []) (24*(xs.length+ys.length)+9)
      (state (intBits (↑(value xs - value ys : ℕ))) [] false [] []) := by
  have ht : (answer xs ys).2 = false :=
    Bool.eq_false_iff.mpr (fun ht => (not_lt_of_ge h) ((answer_lt xs ys).mp ht))
  have hr := restore_runs 0 (answer xs ys).2 (answer xs ys).1.reverse
  rw [List.foldl_reverse, List.length_reverse] at hr
  have he := (run_spec xs ys).seq (hr.seq ((pad_runs 0 _).seq
    (Cmd.Runs.push (r := 0) (a := false))))
  apply (he.mono ?_).congr
  · rw [ht,← answer_sub xs ys h]
    let z := value (answer xs ys).1
    have hz : (if z.bits = [] then [false] else z.bits) = natBits z := by
      by_cases h0 : z = 0
      · simp [h0,natBits]
      have hn : z.bits ≠ [] := by
        intro hh
        have hv := value_bits z
        rw [hh] at hv
        exact h0 hv.symm
      simp [hn,natBits,h0]
    funext r
    match r with
    | 0 =>
      change false :: (if z.bits = [] then [false] else z.bits) = intBits z
      rw [hz]; simp [intBits]
    | 1 | 2 | 3 | 4 => rfl
    | k+5 => simp [state]
  · unfold answer
    rw [diff_length]
    omega


def input (a b : ℕ) : Cmd.Store
  | 0 => intBits a
  | 1 => intBits b
  | _ => []

def unpack : Cmd := .pop 0 ;; .pop 1 ;; .push 2 false

theorem unpack_runs (a b : ℕ) :
    Cmd.Runs unpack (input a b) 3 (state (natBits a) (natBits b) false [] []) := by
  apply (Cmd.Runs.pop.seq (Cmd.Runs.pop.seq Cmd.Runs.push)).congr
  funext r
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => simp [state,input]

def sub : Cmd := unpack ;; subtractCmd ;; .pop 2
def ltCmd : Cmd := unpack ;; run ;; Cmd.clear 3

theorem sub_runs (a b : ℕ) (h : b ≤ a) :
    Cmd.Runs sub (input a b) (24*((natBits a).length+(natBits b).length)+13)
      (fun r => if r = 0 then intBits ((a:ℤ)-b) else []) := by
  have hs := subtract_runs (natBits a) (natBits b) (by simpa using h)
  rw [value_natBits,value_natBits,Nat.cast_sub h] at hs
  apply ((unpack_runs a b).seq (hs.seq (Cmd.Runs.pop (r := 2)))).mono (by omega) |>.congr
  funext r
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => simp [state]

theorem lt_runs (a b : ℕ) :
    Cmd.Runs ltCmd (input a b) (21*((natBits a).length+(natBits b).length)+9)
      (fun r => if r = 2 then [decide (a < b)] else []) := by
  have h := (unpack_runs a b).seq ((run_spec _ _).seq (Cmd.clear_runs 3 _))
  have he : (answer (natBits a) (natBits b)).2 = decide (a < b) := by
    apply Bool.eq_iff_iff.mpr
    rw [answer_lt,value_natBits,value_natBits,decide_eq_true_eq]
  rw [he] at h
  apply (h.mono ?_).congr
  · funext r
    match r with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k+5 => simp [state]
  · simp only [state,List.length_reverse,answer,diff_length]
    omega

end Subtract

/-- Copy a pair into a fresh block, leaving the operands available. -/
def binaryCall (op : Cmd) (i j d : ℕ) : Cmd :=
  (Cmd.copy i d (d+2) ;; Cmd.copy j (d+1) (d+2)) ;;
    op.rename (fun r => d+r)

theorem binary_runs (op : Cmd) (a b T k : ℕ) (w : List Bool)
    (h : Cmd.Runs op (Subtract.input a b) T (fun r => if r = k then w else []))
    (σ : Cmd.Store) (i j d : ℕ) (hi : i < d) (hj : j < d)
    (hx : σ i = intBits a) (hy : σ j = intBits b)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (binaryCall op i j d) σ (9*argLength (a,b)+4+T)
      (Function.update σ (d+k) w) := by
  have h1 := Cmd.copy_runs (a := i) (b := d) (t := d+2)
    (by omega) (by omega) (by omega) σ (hz _ (by omega))
  rw [hx,hz d le_rfl,List.append_nil] at h1
  let s := Function.update σ d (intBits a)
  have hs (r) (hr : r ≠ d) : s r = σ r := Function.update_of_ne hr _ _
  have h2 := Cmd.copy_runs (a := j) (b := d+1) (t := d+2)
    (by omega) (by omega) (by omega) s (by rw [hs _ (by omega), hz _ (by omega)])
  rw [hs j hj.ne,hy,hs (d+1) (by omega),hz _ (by omega),List.append_nil] at h2
  have pre : Cmd.Runs (Cmd.copy i d (d+2) ;; Cmd.copy j (d+1) (d+2)) σ
      (9*argLength (a,b)+4) (Cmd.graft (fun r => d+r) (Subtract.input a b) σ) := by
    apply ((h1.seq h2).mono ?_).congr
    · funext r
      rw [graft_block]
      by_cases hrd : r < d
      · simp [hrd,show r ≠ d+1 by omega,hs _ hrd.ne]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hrd)
      simp only [hrd,ite_false,Nat.add_sub_cancel_left]
      match m with
      | 0 => simp [s,Subtract.input]
      | 1 => simp [Subtract.input]
      | m+2 =>
        rw [Function.update_of_ne (by omega), hs _ (by omega), hz _ (by omega)]
        rfl
    · unfold argLength; dsimp; omega
  have hf : Function.Injective (fun r : ℕ => d+r) := fun _ _ => Nat.add_left_cancel
  apply (pre.seq (h.rename hf σ)).congr
  funext r
  rw [graft_block]
  by_cases hr : r = d+k
  · subst r; simp
  rw [Function.update_of_ne hr]
  split
  · rfl
  · simp [show r-d ≠ k by omega,hz r (by omega)]

def subTime (a b : ℤ) :=
  9*argLength (a,b)+4+(24*((natBits a.toNat).length+(natBits b.toNat).length)+13)

theorem diff_runs (σ : Cmd.Store) (i j d : ℕ) (hi : i < d) (hj : j < d)
    (a b : ℤ) (hb : 0 ≤ b) (hle : b ≤ a)
    (hx : σ i = intBits a) (hy : σ j = intBits b)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (binaryCall Subtract.sub i j d) σ (subTime a b)
      (Function.update σ d (intBits (a-b))) := by
  have ha := hb.trans hle
  have h := binary_runs _ _ _ _ _ _ (Subtract.sub_runs a.toNat b.toNat (by omega))
    σ i j d hi hj (by simpa [Int.toNat_of_nonneg ha]) (by simpa [Int.toNat_of_nonneg hb]) hz
  rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] at h
  exact h

theorem less_runs (σ : Cmd.Store) (i j d : ℕ) (hi : i < d) (hj : j < d)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : σ i = intBits a) (hy : σ j = intBits b)
    (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (binaryCall Subtract.ltCmd i j d) σ (subTime a b)
      (Function.update σ (d+2) [decide (a < b)]) := by
  have h := binary_runs _ _ _ _ _ _ (Subtract.lt_runs a.toNat b.toNat)
    σ i j d hi hj (by simpa [Int.toNat_of_nonneg ha]) (by simpa [Int.toNat_of_nonneg hb]) hz
  rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
    show decide (a.toNat < b.toNat) = decide (a < b) by rw [decide_eq_decide]; omega] at h
  exact h.mono (by unfold subTime; omega)


/-- Work registers 8,9,10 hold bx, 2S-bx and the truncated update. -/
def candidateCmd (M : FastMultiply) : Cmd :=
  M.call 1 3 8 ;; .push 4 false ;; binaryCall Subtract.sub 4 8 9 ;;
    .pop 4 ;; scaledCall M 3 9 2 10

def candidateCost (n : ℕ) (b x : ℤ) (t u : ℕ) :=
  let z := 2*(2:ℤ)^n-b*x
  (9*argLength (b,x)+4+t) + 1 + subTime (2*2^n) (b*x) + 1 +
    (9*argLength (x,z)+4+u+12*n+7)

def candidateStore (σ : Cmd.Store) (n : ℕ) (b x : ℤ) :=
  let z := 2*(2:ℤ)^n-b*x
  Function.update (Function.update (Function.update σ 8 (intBits (b*x))) 9
    (intBits z)) 10 (intBits (x*z/2^n))

theorem double_word (n : ℕ) :
    false :: intBits ((2:ℤ)^n) = intBits (2*2^n : ℤ) := by
  rw [← pow_succ',pow_word,pow_word,List.replicate_succ]
  rfl

theorem candidate_runs (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (b x : ℤ)
    (hb : 0 < b) (hx : 0 ≤ x) (hu : b*x ≤ 2^n)
    (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h3 : σ 3 = intBits x) (h4 : σ 4 = intBits ((2:ℤ)^n))
    (hz : ∀ r, 8 ≤ r → σ r = []) (t u : ℕ)
    (ht : Cmd.Runs M.cleanProgram (operands (b,x)) t (resultStore (b,x)))
    (hs : Cmd.Runs M.cleanProgram (operands (x,2*2^n-b*x)) u
      (resultStore (x,2*2^n-b*x))) :
    Cmd.Runs (candidateCmd M) σ (candidateCost n b x t u) (candidateStore σ n b x) := by
  let z := 2*(2:ℤ)^n-b*x
  let s := Function.update σ 8 (intBits (b*x))
  let v := Function.update s 4 (intBits (2*2^n : ℤ))
  let w := Function.update v 9 (intBits z)
  let q := Function.update w 4 (w 4).tail
  have hmul := M.call_runs (b,x) t ht σ 1 3 8 (by decide) (by decide) h1 h3 hz
  have hp : Cmd.Runs (.push 4 false) s 1 v := by
    apply Cmd.Runs.push.congr
    have he : s 4 = intBits ((2:ℤ)^n) := by simp [s,h4]
    rw [he,double_word]
  have hn := mul_nonneg hb.le hx
  have hsub := diff_runs v 4 8 9 (by decide) (by decide) (2*2^n) (b*x)
    hn (by omega) (by simp [v]) (by simp [v,s]) (by
      intro r hr
      simp [v,s,show r ≠ 4 by omega,show r ≠ 8 by omega,hz r (by omega)])
  have hpop : Cmd.Runs (.pop 4) w 1 q := Cmd.Runs.pop
  have he : q = Function.update s 9 (intBits z) := by
    have hr : (w 4).tail = s 4 := by simp [w,v,s,← double_word,h4]
    unfold q
    rw [hr]
    funext r
    by_cases h : r = 4
    · subst r; simp
    by_cases h9 : r = 9
    · subst r; simp [w]
    simp [h,h9,w,v]
  have hscale := scaled_runs M (x,z) (mul_nonneg hx (by unfold z; omega)) u hs q
    3 9 2 10 (by decide) (by decide) (by decide) (by simp [he,s,h3]) (by simp [he])
    (by intro r hr; simp [he,s,show r ≠ 8 by omega,show r ≠ 9 by omega,hz r (by omega)])
  have hlen : (q 2).length = n := by simp [he,s,h2]
  rw [hlen] at hscale
  apply ((hmul.seq (hp.seq (hsub.seq (hpop.seq hscale)))).mono ?_).congr
  · rw [he]; rfl
  · unfold candidateCost
    dsimp only [z]
    omega


theorem increment_bits (a : ℕ) : Multiply.increment a.bits = (a+1).bits := by
  induction a using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b with
    | false =>
      rw [show Nat.bit false n + 1 = Nat.bit true n by simp [Nat.bit],
        Nat.bits_append_bit _ _ (fun _ => rfl)]
      rfl
    | true =>
      rw [show Nat.bit true n + 1 = Nat.bit false (n+1) by simp [Nat.bit]; omega,
        Nat.bits_append_bit _ _ (by omega), Multiply.increment, ih]

theorem increment_natBits (a : ℕ) :
    Multiply.increment (natBits a) = natBits (a+1) := by
  by_cases h : a = 0
  · subst a; rfl
  simp [natBits,h,increment_bits]

def plusOne (i d : ℕ) : Cmd :=
  Cmd.copy i d (d+1) ;; .pop d ;;
    Multiply.incrementMachine.rename (fun r => d+r) ;; .push d false

theorem plusOne_runs (σ : Cmd.Store) (i d : ℕ) (hi : i < d)
    (x : ℤ) (hx : 0 ≤ x) (he : σ i = intBits x) (hz : ∀ r, d ≤ r → σ r = []) :
    Cmd.Runs (plusOne i d) σ (17*(intBits x).length+12)
      (Function.update σ d (intBits (x+1))) := by
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le hx
  have cp := Cmd.copy_runs (a := i) (b := d) (t := d+1) hi.ne
    (by omega) (by omega) σ (hz _ (by omega))
  rw [he,hz d le_rfl,List.append_nil] at cp
  have hp := Cmd.Runs.pop (σ := Function.update σ d (intBits a)) (r := d)
  rw [Function.update_self,Function.update_idem,show (intBits a).tail = natBits a by simp [intBits]] at hp
  have hf : Function.Injective (fun r : ℕ => d+r) := fun _ _ => Nat.add_left_cancel
  have hg (l : List Bool) :
      Cmd.graft (fun r => d+r) (Multiply.incStore (fun _ => []) l [] []) σ =
        Function.update σ d l := by
    funext r
    rw [graft_block]
    by_cases h : r = d
    · subst r; simp
    rw [Function.update_of_ne h]
    split
    · rfl
    · simp [Multiply.incStore,show r-d ≠ 0 by omega,hz r (by omega)]
  have hm := (Multiply.incrementMachine_runs (fun _ => []) (natBits a)).rename hf σ
  rw [hg,hg,increment_natBits] at hm
  apply ((cp.seq (hp.seq (hm.seq (Cmd.Runs.push (r := d) (a := false))))).mono ?_).congr
  · rw [Function.update_self,Function.update_idem,← Nat.cast_one (R := ℤ),← Nat.cast_add]
    exact congrArg (Function.update σ d) ((show ∀ z : ℕ, false :: natBits z = intBits z by intro z; simp [intBits]) (a+1))
  · simp only [intBits,List.length_cons,Int.natAbs_natCast]
    omega


def trialCmd (M : FastMultiply) : Cmd :=
  plusOne 10 11 ;; M.call 1 11 12 ;; binaryCall Subtract.ltCmd 4 12 13

def trialStore (σ : Cmd.Store) (b S y : ℤ) :=
  Function.update (Function.update (Function.update σ 11 (intBits (y+1)))
    12 (intBits (b*(y+1)))) 15 [decide (S < b*(y+1))]

def trialCost (b S y : ℤ) (t : ℕ) :=
  17*(intBits y).length+12 + (9*argLength (b,y+1)+4+t) + subTime S (b*(y+1))

theorem trial_runs (M : FastMultiply) (σ : Cmd.Store) (b S y : ℤ)
    (hb : 0 < b) (hs : 0 < S) (hy : 0 ≤ y)
    (h1 : σ 1 = intBits b) (h4 : σ 4 = intBits S) (h10 : σ 10 = intBits y)
    (hz : ∀ r, 11 ≤ r → σ r = []) (t : ℕ)
    (ht : Cmd.Runs M.cleanProgram (operands (b,y+1)) t (resultStore (b,y+1))) :
    Cmd.Runs (trialCmd M) σ (trialCost b S y t) (trialStore σ b S y) := by
  let s := Function.update σ 11 (intBits (y+1))
  let v := Function.update s 12 (intBits (b*(y+1)))
  have hp := plusOne_runs σ 10 11 (by decide) y hy h10 hz
  have hm := M.call_runs (b,y+1) t ht s 1 11 12 (by decide) (by decide)
    (by simp [s,h1]) (by simp [s])
    (by intro r hr; simp [s,show r ≠ 11 by omega,hz r (by omega)])
  have hl := less_runs v 4 12 13 (by decide) (by decide) S (b*(y+1)) hs.le
    (by positivity) (by simp [v,s,h4]) (by simp [v])
    (by intro r hr; simp [v,s,show r ≠ 11 by omega,show r ≠ 12 by omega,hz r (by omega)])
  exact (hp.seq (hm.seq hl)).mono (by unfold trialCost; omega)


def chooseCmd : Cmd :=
  Cmd.clear 3 ;; .branch 15 .skip (Cmd.copy 11 3 13) (Cmd.copy 10 3 13)

def chosen (b S y : ℤ) := if b*(y+1) ≤ S then y+1 else y

theorem choose_runs (σ : Cmd.Store) (b S y : ℤ)
    (h10 : σ 10 = intBits y) (h13 : σ 13 = []) :
    let τ := trialStore σ b S y
    Cmd.Runs chooseCmd τ (2*(τ 3).length+9*(intBits (chosen b S y)).length+4)
      (Function.update τ 3 (intBits (chosen b S y))) := by
  let τ := trialStore σ b S y
  let v := Function.update τ 3 []
  have hv : v 13 = [] := by simp [v,τ,trialStore,h13]
  have hc (i : ℕ) (hi : i ≠ 3) (hi' : i ≠ 13) :
      Cmd.Runs (Cmd.copy i 3 13) v (9*(v i).length+2)
        (Function.update τ 3 (v i)) := by
    have h := Cmd.copy_runs hi hi' (by decide : (3:ℕ) ≠ 13) v hv
    rw [show v 3 = [] by simp [v], List.append_nil] at h
    apply h.congr
    unfold v
    rw [Function.update_idem]
  have hb : v 15 = [decide (S < b*(y+1))] := by simp [v,τ,trialStore]
  have h : Cmd.Runs (.branch 15 .skip (Cmd.copy 11 3 13) (Cmd.copy 10 3 13)) v
      (9*(intBits (chosen b S y)).length+2+1)
      (Function.update τ 3 (intBits (chosen b S y))) := by
    apply Cmd.Runs.branch
    rw [hb]
    by_cases ht : S < b*(y+1)
    · have hu := hc 10 (by decide) (by decide)
      rw [show v 10 = intBits y by simp [v,τ,trialStore,h10]] at hu
      simpa [Cmd.select,chosen,ht,not_le.mpr ht] using hu
    · have hu := hc 11 (by decide) (by decide)
      rw [show v 11 = intBits (y+1) by simp [v,τ,trialStore]] at hu
      simpa [Cmd.select,chosen,ht,le_of_not_gt ht] using hu
  exact ((Cmd.clear_runs 3 τ).seq h).mono (by dsimp only [τ]; omega)

def updateCmd (M : FastMultiply) : Cmd := candidateCmd M ;; trialCmd M ;; chooseCmd

def approx (n : ℕ) (b x : ℤ) := x*(2*2^n-b*x)/2^n

def updateStore (σ : Cmd.Store) (n : ℕ) (b x : ℤ) :=
  Function.update (trialStore (candidateStore σ n b x) b (2^n) (approx n b x))
    3 (intBits (refineInv b (2^n) x))

theorem update_runs (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (b x : ℤ)
    (hb : 0 < b) (hx : 0 ≤ x) (hu : b*x ≤ 2^n)
    (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h3 : σ 3 = intBits x) (h4 : σ 4 = intBits ((2:ℤ)^n))
    (hz : ∀ r, 8 ≤ r → σ r = []) (t u v : ℕ)
    (ht : Cmd.Runs M.cleanProgram (operands (b,x)) t (resultStore (b,x)))
    (hs : Cmd.Runs M.cleanProgram (operands (x,2*2^n-b*x)) u (resultStore (x,2*2^n-b*x)))
    (hv : Cmd.Runs M.cleanProgram (operands (b,approx n b x+1)) v
      (resultStore (b,approx n b x+1))) :
    Cmd.Runs (updateCmd M) σ
      (candidateCost n b x t u + (trialCost b (2^n) (approx n b x) v +
        (2*(intBits x).length+9*(intBits (refineInv b (2^n) x)).length+4)))
      (updateStore σ n b x) := by
  let s := candidateStore σ n b x
  have hz' (r) (hr : 11 ≤ r) : s r = [] := by
    simp [s,candidateStore,show r ≠ 8 by omega,show r ≠ 9 by omega,
      show r ≠ 10 by omega,hz r (by omega)]
  have hy : 0 ≤ approx n b x := Int.ediv_nonneg
    (mul_nonneg hx (by have := mul_nonneg hb.le hx; omega)) (by positivity)
  have hc := candidate_runs M σ n b x hb hx hu h1 h2 h3 h4 hz t u ht hs
  have h10 : s 10 = intBits (approx n b x) := by simp [s,candidateStore,approx]
  have hp := trial_runs M s b (2^n) _ hb (by positivity) hy
    (by simp [s,candidateStore,h1]) (by simp [s,candidateStore,h4]) h10 hz' v hv
  have hd := choose_runs s b (2^n) _ h10 (hz' 13 (by decide))
  have he : trialStore s b (2^n) (approx n b x) 3 = intBits x := by
    simp [trialStore,s,candidateStore,h3]
  dsimp only at hd
  rw [he] at hd
  exact hc.seq (hp.seq hd)


def resetStage := (eraseWork 8).rename (fun r => 7+r)

theorem reset_runs (σ : Cmd.Store) (n : ℕ) (b x : ℤ) (T : ℕ)
    (hz : ∀ r, 8 ≤ r → σ r = [])
    (hl : ∀ r, 8 ≤ r → (updateStore σ n b x r).length ≤ T) :
    Cmd.Runs resetStage (updateStore σ n b x) (8*(2*(T+(σ 7).length)+1))
      (Function.update σ 3 (intBits (refineInv b (2^n) x))) := by
  let τ := updateStore σ n b x
  let s : Cmd.Store := fun r => τ (7+r)
  have hf : Function.Injective (fun r : ℕ => 7+r) := fun _ _ => Nat.add_left_cancel
  have hs (r) : (s r).length ≤ T+(σ 7).length := by
    cases r with
    | zero => simp [s,τ,updateStore,trialStore,candidateStore]
    | succ r => exact (hl (7+r.succ) (by omega)).trans (by omega)
  have h := (erase_runs s 8 _ hs).rename hf τ
  have he : Cmd.graft (fun r => 7+r) s τ = τ := by
    funext r
    rw [graft_block]
    split
    · rfl
    · unfold s; rw [Nat.add_sub_of_le (by omega)]
  rw [he] at h
  apply h.congr
  funext r
  rw [graft_block]
  by_cases hr : r < 7
  · simp only [hr,ite_true]
    by_cases h3 : r = 3
    · subst r; simp [τ,updateStore]
    simp [τ,updateStore,trialStore,candidateStore,h3,show r ≠ 8 by omega,
      show r ≠ 9 by omega,show r ≠ 10 by omega,show r ≠ 11 by omega,
      show r ≠ 12 by omega,show r ≠ 15 by omega]
  simp only [hr,ite_false,erased,s,Nat.add_sub_of_le (show 7 ≤ r by omega)]
  by_cases h7 : r = 7
  · subst r; simp [τ,updateStore,trialStore,candidateStore]
  rw [Function.update_of_ne (by omega),hz r (by omega)]
  split
  · have hgt : 15 < r := by omega
    simp [τ,updateStore,trialStore,candidateStore,show r ≠ 3 by omega,show r ≠ 8 by omega,
      show r ≠ 9 by omega,show r ≠ 10 by omega,show r ≠ 11 by omega,
      show r ≠ 12 by omega,show r ≠ 15 by omega,hz r (by omega)]
  · rfl


def iteration (M : FastMultiply) : Cmd := updateCmd M ;; resetStage ;; .pop 7

def iterState (σ : Cmd.Store) (x : ℤ) (k : ℕ) :=
  Function.update (Function.update σ 3 (intBits x)) 7 (List.replicate k false)

theorem iteration_runs (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (b x : ℤ)
    (hb : 0 < b) (hx : 0 ≤ x) (hu : b*x ≤ 2^n)
    (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h4 : σ 4 = intBits ((2:ℤ)^n)) (hz : ∀ r, 8 ≤ r → σ r = []) (k : ℕ) :
    ∃ T, Cmd.Runs (iteration M) (iterState σ x (k+1)) T
      (iterState σ (refineInv b (2^n) x) k) := by
  obtain ⟨t,_,run⟩ := Cmd.affordable_iff.mp M.clean_affordable
  let s := iterState σ x (k+1)
  have h0 (r) (hr : 8 ≤ r) : s r = [] := by
    simp [s,iterState,show r ≠ 3 by omega,show r ≠ 7 by omega,hz r hr]
  have h := update_runs M s n b x hb hx hu (by simp [s,iterState,h1])
    (by simp [s,iterState,h2]) (by simp [s,iterState]) (by simp [s,iterState,h4])
    h0 _ _ _ (run _) (run _) (run _)
  have hr := reset_runs s n b x _ h0 (fun r hr => (h.length_le r).trans
    (by rw [h0 r hr,List.length_nil,zero_add]))
  refine ⟨_, (h.seq (hr.seq (Cmd.Runs.pop (r := 7)))).congr ?_⟩
  funext r
  by_cases h7 : r = 7
  · subst r; simp [s,iterState,List.replicate_succ]
  by_cases h3 : r = 3
  · subst r; simp [s,iterState]
  simp [s,iterState,h7,h3]

def inverseCmd (M : FastMultiply) := Cmd.loop 7 (iteration M)

theorem inverse_runs (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (b seed : ℤ)
    (hb : 0 < b) (hx : 0 ≤ seed) (hu : b*seed ≤ 2^n)
    (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h4 : σ 4 = intBits ((2:ℤ)^n)) (hz : ∀ r, 8 ≤ r → σ r = []) (k : ℕ) :
    ∃ T, Cmd.Runs (inverseCmd M) (iterState σ seed k) T
      (iterState σ (invIter b (2^n) seed k) 0) := by
  let x := invIter b (2^n) seed
  let s := fun i => iterState σ (x i) (k-i)
  have step (i : ℕ) : ∃ T, Cmd.Runs (iteration M)
      (iterState σ (x i) (k-(i+1)+1)) T (s (i+1)) := by
    obtain ⟨hl,hh⟩ := inv_range _ _ _ hb (by positivity) hx hu i
    exact iteration_runs M σ n b (x i) hb hl hh h1 h2 h4 hz _
  choose t ht using step
  have hr := Cmd.Runs.loop (K := k) (s := s) (T := t) (c := iteration M) (r := 7)
    (by intro i hi; simp [s,iterState]; omega) (by simp [s,iterState])
    (by intro i hi; have h := ht i; rw [show k-(i+1)+1 = k-i by omega] at h; exact h)
  rw [show s k = iterState σ (x k) 0 by simp [s]] at hr
  exact ⟨_,hr⟩


def reciprocalCmd (M : FastMultiply) := initNewton ;; inverseCmd M

/-- One common time bound for all operand pairs of a given total width. -/
theorem uniform_mul (M : FastMultiply) :
    ∃ (B : Budget) (T : ℕ → ℕ), ∀ m, (T m : ℝ) ≤ B.soft m ∧
      ∀ p, argLength p ≤ m → Cmd.Runs M.cleanProgram (operands p) (T m) (resultStore p) := by
  obtain ⟨t,cost,runs⟩ := Cmd.affordable_iff.mp M.clean_affordable
  obtain ⟨B,hB⟩ := cost.to_soft (by intro i; simp only [argLength,length_intBits]; omega)
  refine ⟨B, fun m => ⌊B.soft m⌋₊, fun m => ⟨Nat.floor_le (B.soft_nonneg m), ?_⟩⟩
  intro p hp
  exact (runs p).mono (Nat.le_floor ((hB p).trans (B.soft_mono hp)))

theorem update_widths (n : ℕ) (b x : ℤ) (hb : 0 < b) (hbs : b ≤ 2^n)
    (hx : 0 ≤ x) (hu : b*x ≤ 2^n) :
    let S := (2:ℤ)^n
    let y := approx n b x
    argLength (b,x) ≤ 2*n+6 ∧ argLength (x,2*S-b*x) ≤ 2*n+6 ∧
    argLength (b,y+1) ≤ 2*n+6 ∧
    subTime (2*S) (b*x) ≤ 66*(n+3)+17 ∧ subTime S (b*(y+1)) ≤ 66*(n+3)+17 ∧
    (intBits x).length ≤ n+3 ∧ (intBits y).length ≤ n+3 ∧
    (intBits (refineInv b S x)).length ≤ n+3 := by
  let S := (2:ℤ)^n
  let y := approx n b x
  have hs : 0 < S := by unfold S; positivity
  have hn := mul_nonneg hb.le hx
  have hy : 0 ≤ y := Int.ediv_nonneg (mul_nonneg hx (by omega)) hs.le
  have hby : b*y ≤ S := by
    have hf : S*y ≤ x*(2*S-b*x) := (floor_bounds _ _ hs).1
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [mul_le_mul_of_nonneg_left hf hb.le,sq_nonneg (S-b*x)]
  have hxs : x ≤ S := by change b*x ≤ S at hu; nlinarith
  have hys : y ≤ S := by nlinarith
  have htrial : 0 ≤ b*(y+1) ∧ b*(y+1) ≤ 2*S := by
    change b ≤ S at hbs
    constructor <;> nlinarith
  have hsub (a c : ℤ) (ha : 0 ≤ a ∧ a ≤ 2*S) (hc : 0 ≤ c ∧ c ≤ 2*S) :
      subTime a c ≤ 66*(n+3)+17 := by
    have h (z : ℤ) (hz : 0 ≤ z ∧ z ≤ 2*S) :
        (natBits z.toNat).length ≤ n+3 := by
      have hl := small_length hz
      rw [length_intBits] at hl
      rw [length_natBits,show z.toNat = z.natAbs by omega]
      omega
    have := h a ha
    have := h c hc
    have := small_length ha
    have := small_length hc
    simp only [subTime,argLength]
    omega
  have hp (a c : ℤ) (ha : 0 ≤ a ∧ a ≤ 2*S) (hc : 0 ≤ c ∧ c ≤ 2*S) :
      argLength (a,c) ≤ 2*n+6 := by
    have := small_length ha
    have := small_length hc
    simp only [argLength]
    omega
  change b*x ≤ S at hu
  change b ≤ S at hbs
  refine ⟨hp _ _ (by omega) (by omega), hp _ _ (by omega) (by omega),
    hp _ _ (by omega) (by omega), hsub _ _ (by omega) (by omega),
    hsub _ _ (by omega) htrial, small_length (by omega), small_length (by omega), ?_⟩
  have he : refineInv b S x = if b*(y+1) ≤ S then y+1 else y := rfl
  rw [he]
  apply small_length
  split <;> omega


/-- Uniform bound for the actual loop body, including the reset and counter pop. -/
theorem iteration_bound (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (b x : ℤ)
    (hb : 0 < b) (hbs : b ≤ 2^n) (hx : 0 ≤ x) (hu : b*x ≤ 2^n)
    (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h4 : σ 4 = intBits ((2:ℤ)^n)) (hz : ∀ r, 8 ≤ r → σ r = [])
    (k : ℕ) (hk : k < n) (T : ℕ)
    (run : ∀ p, argLength p ≤ 2*n+6 →
      Cmd.Runs M.cleanProgram (operands p) T (resultStore p)) :
    Cmd.Runs (iteration M) (iterState σ x (k+1)) (6000*(n+3)+51*T)
      (iterState σ (refineInv b (2^n) x) k) := by
  obtain ⟨hA,hB,hC,hD,hE,hX,hY,hR⟩ := update_widths n b x hb hbs hx hu
  let s := iterState σ x (k+1)
  have h0 (r) (hr : 8 ≤ r) : s r = [] := by
    simp [s,iterState,show r ≠ 3 by omega,show r ≠ 7 by omega,hz r hr]
  have h := update_runs M s n b x hb hx hu (by simp [s,iterState,h1])
    (by simp [s,iterState,h2]) (by simp [s,iterState]) (by simp [s,iterState,h4])
    h0 T T T (run _ hA) (run _ hB) (run _ hC)
  have hr := reset_runs s n b x _ h0 (fun r hr => (h.length_le r).trans
    (by rw [h0 r hr,List.length_nil,zero_add]))
  apply ((h.seq (hr.seq (Cmd.Runs.pop (r := 7)))).mono ?_).congr
  · funext r
    by_cases h7 : r = 7
    · subst r; simp [s,iterState,List.replicate_succ]
    by_cases h3 : r = 3
    · subst r; simp [s,iterState]
    simp [s,iterState,h7,h3]
  · rw [show (s 7).length = k+1 by simp [s,iterState]]
    simp only [candidateCost,trialCost]
    omega

theorem inverse_bound (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (b seed : ℤ)
    (hb : 0 < b) (hbs : b ≤ 2^n) (hx : 0 ≤ seed) (hu : b*seed ≤ 2^n)
    (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h4 : σ 4 = intBits ((2:ℤ)^n)) (hz : ∀ r, 8 ≤ r → σ r = [])
    (T : ℕ) (run : ∀ p, argLength p ≤ 2*n+6 →
      Cmd.Runs M.cleanProgram (operands p) T (resultStore p)) :
    Cmd.Runs (inverseCmd M) (iterState σ seed n.size)
      (n.size*(6000*(n+3)+51*T+1)+1)
      (iterState σ (invIter b (2^n) seed n.size) 0) := by
  let x := invIter b (2^n) seed
  let s := fun i => iterState σ (x i) (n.size-i)
  have hn : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have step (i : ℕ) (hi : i < n.size) :
      Cmd.Runs (iteration M) (s i) (6000*(n+3)+51*T) (s (i+1)) := by
    obtain ⟨hl,hh⟩ := inv_range _ _ _ hb (by positivity) hx hu i
    have h := iteration_bound M σ n b (x i) hb hbs hl hh h1 h2 h4 hz
      (n.size-(i+1)) (by omega) T run
    rw [show n.size-(i+1)+1 = n.size-i by omega] at h
    exact h
  have hr := Cmd.Runs.loop_uniform (K := n.size) (s := s) (r := 7)
    (by intro i hi; simp [s,iterState]; omega) (by simp [s,iterState]) step
  rw [show s n.size = iterState σ (x n.size) 0 by simp [s]] at hr
  exact hr


/-- Absorb the affine width conversion into a single budget on positive lengths. -/
theorem width_budget (B : Budget) :
    ∃ C : Budget, ∀ n : ℕ, 0 < n → B.soft (2*n+6) ≤ C.soft n := by
  let L : {n : ℕ // 0 < n} → ℕ := fun i => i.val
  let m := fun i => 2*L i+6
  have h : PolySoft L (fun _ => 1) (fun i => (m i:ℝ)) := by
    have hs : PolySoft L (fun _ => 1) (fun i => ((L i+1:ℕ):ℝ)) := PolySoft.size
    apply (PolySoft.mul_poly (K := fun _ => (6:ℝ)) 6 0 (fun _ => by norm_num) hs).of_le
    intro i
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (L i)]
  obtain ⟨C,hC⟩ := (PolySoft.soft_comp (fun _ => le_rfl) h B).to_soft (fun i => i.property)
  exact ⟨C,fun n hn => hC ⟨n,hn⟩⟩

def reciprocalTime (n T : ℕ) := 64*n+50+(n.size*(6000*(n+3)+51*T+1)+1)

theorem reciprocal_budget (D : Budget) :
    ∃ B : Budget, ∀ n T : ℕ, 0 < n → (T:ℝ) ≤ D.soft (2*n+6) →
      (reciprocalTime n T:ℝ) ≤ B.soft n := by
  let A := (Budget.unit.scale 6100 (by norm_num)).join (D.scale 51 (by norm_num))
  let c := 3/Real.log 2+5
  have hc : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  let E : Budget := ⟨c*A.factor,mul_pos hc A.positive,A.degree+1⟩
  obtain ⟨B,hB⟩ := width_budget E
  refine ⟨B,?_⟩
  intro n T hn ht
  let m := 2*n+6
  have hA : ((6100*(n+3)+51*T : ℕ):ℝ) ≤ A.soft m := by
    apply le_trans _ (Budget.soft_add_le _ _ _)
    rw [Budget.soft_scale,Budget.soft_unit,Budget.soft_scale]
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : reciprocalTime n T ≤ (3*n.size+2)*(6100*(n+3)+51*T) := by
    unfold reciprocalTime
    nlinarith
  apply le_trans _ (hB n hn)
  calc
    _ ≤ (((3*n.size+2)*(6100*(n+3)+51*T) : ℕ):ℝ) := by exact_mod_cast he
    _ ≤ (c*Real.log (2+m))*A.soft m := by
      rw [Nat.cast_mul]
      apply mul_le_mul _ hA (by positivity)
      · exact (by positivity : 0 ≤ 3*(n.size:ℝ)+2).trans (rounds_log n)
      · push_cast; exact rounds_log n
    _ = E.soft m := by simp only [E,Budget.soft,pow_succ]; ring

theorem reciprocal_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ (a : ℤ) (b : ℕ), 0 < b →
    ∀ σ : Cmd.Store, σ 0 = intBits a → σ 1 = intBits b →
    (∀ r, 2 ≤ r → σ r = []) →
    let n := a.natAbs.size+b.size
    ∃ T : ℕ, (T:ℝ) ≤ B.soft n ∧ Cmd.Runs (reciprocalCmd M) σ T
      (iterState (prepared σ a b) (invIter b (2^n) (2^a.natAbs.size) n.size) 0) := by
  obtain ⟨D,time,hm⟩ := uniform_mul M
  obtain ⟨B,hB⟩ := reciprocal_budget D
  refine ⟨B,?_⟩
  intro a b hb σ ha h1 hz
  let n := a.natAbs.size+b.size
  have hn : 0 < n := by have := Nat.size_pos.mpr hb; unfold n; omega
  have hbs : (b:ℤ) ≤ 2^n := by
    exact_mod_cast (Nat.lt_size_self b).le.trans
      (Nat.pow_le_pow_right (by decide) (show b.size ≤ n by unfold n; omega))
  let s := prepared σ a b
  have hp := initialize_runs σ a b hb ha h1 (fun r hr _ => hz r hr)
  have hseed : (b:ℤ)*2^a.natAbs.size ≤ 2^n := by
    unfold n
    rw [add_comm,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_size_self b).le) (by positivity)
  have ht := inverse_bound M s n b (2^a.natAbs.size) (by omega) hbs (by positivity)
    hseed (by simp [s,prepared,h1]) (by simp [s,prepared,n,Nat.size_eq_bits_len,add_comm])
    (by simp [s,prepared,n])
    (by intro r hr; simp [s,prepared,show r ≠ 2 by omega,show r ≠ 3 by omega,
      show r ≠ 4 by omega,hz r (by omega)]) _ (hm (2*n+6)).2
  have he : iterState s (2^a.natAbs.size) n.size = initialized σ a b := by
    have hs : Function.update s 3 (intBits ((2:ℤ)^a.natAbs.size)) = s := by
      have h3 : s 3 = intBits ((2:ℤ)^a.natAbs.size) := by simp [s,prepared]
      rw [← h3,Function.update_eq_self]
    unfold iterState
    rw [hs]
    rfl
  rw [he] at ht
  exact ⟨_, hB n _ hn (hm (2*n+6)).1, hp.seq ht⟩


theorem reciprocal_runs (M : FastMultiply) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (σ : Cmd.Store) (ha : σ 0 = intBits a) (h1 : σ 1 = intBits b)
    (hz : ∀ r, 2 ≤ r → σ r = []) :
    let n := a.natAbs.size+b.size
    ∃ T, Cmd.Runs (reciprocalCmd M) σ T
      (iterState (prepared σ a b) (invIter b (2^n) (2^a.natAbs.size) n.size) 0) := by
  obtain ⟨_,h⟩ := reciprocal_soft M
  obtain ⟨T,_,hr⟩ := h a b hb σ ha h1 hz
  exact ⟨T,hr⟩


/-- Copy a nonnegative candidate or correct the quotient and remainder once. -/
def correctCmd : Cmd :=
  .branch 13 .skip (plusOne 8 14 ;; binaryCall Subtract.sub 10 1 15)
    (Cmd.copy 8 14 16 ;; Cmd.copy 10 15 16)

def corrected (σ : Cmd.Store) (p : ℤ × ℤ) :=
  Function.update (Function.update σ 14 (intBits p.1)) 15 (intBits p.2)

def correctionTime (q r b : ℤ) :=
  17*(intBits q).length+9*(intBits r).length+subTime r b+13

theorem correct_runs (σ : Cmd.Store) (q r b : ℤ) (hq : 0 ≤ q) (hb : 0 < b)
    (h1 : σ 1 = intBits b) (h8 : σ 8 = intBits q) (h10 : σ 10 = intBits r)
    (h13 : σ 13 = [decide (r < b)]) (hz : ∀ i, 14 ≤ i → σ i = []) :
    Cmd.Runs correctCmd σ (correctionTime q r b)
      (corrected σ (if r < b then (q,r) else (q+1,r-b))) := by
  unfold correctionTime
  apply Cmd.Runs.branch
  rw [h13]
  by_cases hr : r < b
  · simp only [hr,decide_true,ite_true,Cmd.select]
    have cp := Cmd.copy_runs (a := 8) (b := 14) (t := 16) (by decide) (by decide)
      (by decide) σ (hz _ (by decide))
    rw [h8,hz 14 le_rfl,List.append_nil] at cp
    let s := Function.update σ 14 (intBits q)
    have cr := Cmd.copy_runs (a := 10) (b := 15) (t := 16) (by decide) (by decide)
      (by decide) s (by simp [s,hz 16 (by decide)])
    rw [show s 10 = intBits r by simp [s,h10],show s 15 = [] by simp [s,hz 15 (by decide)],
      List.append_nil] at cr
    exact (cp.seq cr).mono (by omega)
  · simp only [hr,decide_false,ite_false,Cmd.select]
    have hp := plusOne_runs σ 8 14 (by decide) q hq h8 hz
    let s := Function.update σ 14 (intBits (q+1))
    have hd := diff_runs s 10 1 15 (by decide) (by decide) r b hb.le (by omega)
      (by simp [s,h10]) (by simp [s,h1])
      (by intro i hi; simp [s,show i ≠ 14 by omega,hz i (by omega)])
    exact (hp.seq hd).mono (by omega)


def finishCmd (M : FastMultiply) : Cmd :=
  scaledCall M 0 3 2 8 ;; M.call 1 8 9 ;; binaryCall Subtract.sub 0 9 10 ;;
    binaryCall Subtract.ltCmd 10 1 11 ;; correctCmd

def finishStore (σ : Cmd.Store) (a b q : ℤ) :=
  let r := a-b*q
  Function.update (Function.update (Function.update (Function.update σ 8
    (intBits q)) 9 (intBits (b*q))) 10 (intBits r)) 13 [decide (r < b)]

theorem finish_runs (M : FastMultiply) (σ : Cmd.Store) (n : ℕ) (a b x : ℤ)
    (ha : 0 ≤ a) (has : a < 2^n) (hb : 0 < b) (hbs : b ≤ 2^n)
    (hx : 0 ≤ x) (hu : b*x ≤ 2^n)
    (h0 : σ 0 = intBits a) (h1 : σ 1 = intBits b) (h2 : (σ 2).length = n)
    (h3 : σ 3 = intBits x) (hz : ∀ r, 8 ≤ r → σ r = [])
    (T : ℕ) (run : ∀ p, argLength p ≤ 2*n+6 →
      Cmd.Runs M.cleanProgram (operands p) T (resultStore p)) :
    Cmd.Runs (finishCmd M) σ (400*(n+3)+2*T)
      (corrected (finishStore σ a b (a*x/2^n)) (finish a b (2^n) x)) := by
  let S := (2:ℤ)^n
  let q := a*x/S
  let r := a-b*q
  have hs : 0 < S := by unfold S; positivity
  change a < S at has
  change b ≤ S at hbs
  change b*x ≤ S at hu
  have hq : 0 ≤ q := Int.ediv_nonneg (mul_nonneg ha hx) hs.le
  have hqa : b*q ≤ a := by
    have hf : S*q ≤ a*x := (floor_bounds _ _ hs).1
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [mul_le_mul_of_nonneg_left hf hb.le,mul_le_mul_of_nonneg_left hu ha]
  have hxs : x ≤ S := by nlinarith
  have hqs : q ≤ S := by nlinarith
  have hprod := mul_nonneg hb.le hq
  have hr : 0 ≤ r := sub_nonneg.mpr hqa
  have hrs : r ≤ S := by unfold r; omega
  have hw (z : ℤ) (l : 0 ≤ z) (u : z ≤ S) : (intBits z).length ≤ n+3 :=
    small_length ⟨l,by unfold S at *; omega⟩
  have hl (z : ℤ) (l : 0 ≤ z) (u : z ≤ S) : (natBits z.toNat).length ≤ n+3 := by
    have h := hw z l u
    rw [length_intBits] at h
    rw [length_natBits,show z.toNat = z.natAbs by omega]
    omega
  have hA : argLength (a,x) ≤ 2*n+6 := by
    have := hw a ha has.le
    have := hw x hx hxs
    simp only [argLength]; omega
  have hB : argLength (b,q) ≤ 2*n+6 := by
    have := hw b hb.le hbs
    have := hw q hq hqs
    simp only [argLength]; omega
  let s := Function.update σ 8 (intBits q)
  let t := Function.update s 9 (intBits (b*q))
  let u := Function.update t 10 (intBits r)
  let v := Function.update u 13 [decide (r < b)]
  have h8 := scaled_runs M (a,x) (mul_nonneg ha hx) T (run _ hA) σ 0 3 2 8
    (by decide) (by decide) (by decide) h0 h3 hz
  rw [h2] at h8
  have h9 := M.call_runs (b,q) T (run _ hB) s 1 8 9 (by decide) (by decide)
    (by simp [s,h1]) (by simp [s])
    (by intro i hi; simp [s,show i ≠ 8 by omega,hz i (by omega)])
  have ht (i) (hi : 10 ≤ i) : t i = [] := by
    simp [t,s,show i ≠ 8 by omega,show i ≠ 9 by omega,hz i (by omega)]
  have h10 := diff_runs t 0 9 10 (by decide) (by decide) a (b*q) hprod hqa
    (by simp [t,s,h0]) (by simp [t]) ht
  have h11 (i) (hi : 11 ≤ i) : u i = [] := by
    simp [u,show i ≠ 10 by omega,ht i (by omega)]
  have h13 := less_runs u 10 1 11 (by decide) (by decide) r b hr hb.le
    (by simp [u]) (by simp [u,t,s,h1]) h11
  have hc := correct_runs v q r b hq hb (by simp [v,u,t,s,h1]) (by simp [v,u,t,s])
    (by simp [v,u]) (by simp [v])
    (by intro i hi; simp [v,show i ≠ 13 by omega,h11 i (by omega)])
  apply (h8.seq (h9.seq (h10.seq (h13.seq hc)))).mono
  have := hw a ha has.le
  have := hw b hb.le hbs
  have := hw (b*q) hprod (hqa.trans has.le)
  have := hw q hq hqs
  have := hw r hr hrs
  have := hl a ha has.le
  have := hl b hb.le hbs
  have := hl (b*q) hprod (hqa.trans has.le)
  have := hl r hr hrs
  simp only [correctionTime,subTime,argLength] at hA hB ⊢
  omega


def emitPair := Cmd.copy 14 20 22 ;; Cmd.copy 15 21 22

def pairOut (σ : Cmd.Store) (q r : ℤ) :=
  Function.update (Function.update σ 20 (intBits q)) 21 (intBits r)

theorem emit_runs (σ : Cmd.Store) (q r : ℤ) (h14 : σ 14 = intBits q)
    (h15 : σ 15 = intBits r) (hz : ∀ i, 20 ≤ i → σ i = []) :
    Cmd.Runs emitPair σ (9*argLength (q,r)+4) (pairOut σ q r) := by
  have h := Cmd.copy_runs (a := 14) (b := 20) (t := 22) (by decide) (by decide)
    (by decide) σ (hz _ (by decide))
  rw [h14,hz 20 le_rfl,List.append_nil] at h
  let s := Function.update σ 20 (intBits q)
  have g := Cmd.copy_runs (a := 15) (b := 21) (t := 22) (by decide) (by decide)
    (by decide) s (by simp [s,hz 22 (by decide)])
  rw [show s 15 = intBits r by simp [s,h15],show s 21 = [] by simp [s,hz 21 (by decide)],
    List.append_nil] at g
  exact (h.seq g).mono (by simp only [argLength]; omega)

def negateQ := Cmd.pop 20 ;; Cmd.push 20 true

theorem negate_runs (σ : Cmd.Store) (q r : ℤ) (hq : 0 < q) :
    Cmd.Runs negateQ (pairOut σ q r) 2 (pairOut σ (-q) r) := by
  apply (Cmd.Runs.pop.seq Cmd.Runs.push).congr
  funext i
  by_cases hi : i = 20
  · subst i; simp [pairOut,intBits,hq]
  by_cases hj : i = 21
  · subst i; rfl
  simp [pairOut,hi,hj]

def negativeCmd : Cmd :=
  let adjust := plusOne 14 20 ;; binaryCall Subtract.sub 1 15 21
  Cmd.copy 15 16 17 ;; .pop 16 ;; unpad 16 ;;
    .branch 16 emitPair adjust adjust ;; negateQ

def negativeTime (q r b : ℤ) :=
  9*(intBits r).length+10+(9*argLength (q,r)+4+17*(intBits q).length+12+subTime b r)

theorem negative_runs (σ : Cmd.Store) (q r b : ℤ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hlt : r < b) (hne : r = 0 → 0 < q)
    (h1 : σ 1 = intBits b) (h14 : σ 14 = intBits q) (h15 : σ 15 = intBits r)
    (hz : ∀ i, 16 ≤ i → σ i = []) :
    let s := Function.update σ 16 r.natAbs.bits
    Cmd.Runs negativeCmd σ (negativeTime q r b)
      (if r = 0 then pairOut s (-q) 0 else pairOut s (-q-1) (b-r)) := by
  let s := Function.update σ 16 r.natAbs.bits
  have cp := Cmd.copy_runs (a := 15) (b := 16) (t := 17) (by decide) (by decide)
    (by decide) σ (hz _ (by decide))
  rw [h15,hz 16 le_rfl,List.append_nil] at cp
  have hp := Cmd.Runs.pop (σ := Function.update σ 16 (intBits r)) (r := 16)
  rw [Function.update_self,Function.update_idem] at hp
  have hu := unpad_runs (Function.update σ 16 (intBits r).tail) 16 r.natAbs (by simp [intBits])
  rw [Function.update_idem] at hu
  have hs (i) (hi : 20 ≤ i) : s i = [] := by
    simp [s,show i ≠ 16 by omega,hz i (by omega)]
  let adjust := plusOne 14 20 ;; binaryCall Subtract.sub 1 15 21
  let D := 9*argLength (q,r)+4+17*(intBits q).length+12+subTime b r
  have h : Cmd.Runs (.branch 16 emitPair adjust adjust) s (D+1)
      (if r = 0 then pairOut s q r else pairOut s (q+1) (b-r)) := by
    apply Cmd.Runs.branch
    rw [show s 16 = r.natAbs.bits by simp [s]]
    by_cases he : r = 0
    · subst r
      simp only [ite_true]
      exact (emit_runs s q 0 (by simp [s,h14]) (by simp [s,h15]) hs).mono (by unfold D; omega)
    · have hq' := plusOne_runs s 14 20 (by decide) q hq (by simp [s,h14]) hs
      let t := Function.update s 20 (intBits (q+1))
      have hd := diff_runs t 1 15 21 (by decide) (by decide) b r hr hlt.le
        (by simp [t,s,h1]) (by simp [t,s,h15])
        (by intro i hi; simp [t,show i ≠ 20 by omega,hs i (by omega)])
      have hadj : Cmd.Runs adjust s D (pairOut s (q+1) (b-r)) :=
        (hq'.seq hd).mono (by unfold D; omega)
      simp only [he,ite_false]
      cases hw : r.natAbs.bits with
      | nil =>
        have hv := value_bits r.natAbs
        rw [hw] at hv
        change 0 = r.natAbs at hv
        omega
      | cons x xs => cases x <;> exact hadj
  by_cases he : r = 0
  · simp only [he,ite_true] at h
    subst r
    exact (cp.seq (hp.seq (hu.seq (h.seq (negate_runs _ _ _ (hne rfl)))))).mono
      (by unfold negativeTime; dsimp only [D]; omega)
  · simp only [he,ite_false] at h
    simp only [he,ite_false,show -q-1 = -(q+1) by ring]
    exact (cp.seq (hp.seq (hu.seq (h.seq (negate_runs _ _ _ (by omega)))))).mono
      (by unfold negativeTime D; omega)


def magnitudeCmd (M : FastMultiply) := (Cmd.pop 0 ;; Cmd.push 0 false) ;; finishCmd M

def inverseState (σ : Cmd.Store) (a : ℤ) (b : ℕ) :=
  let n := a.natAbs.size+b.size
  iterState (prepared σ a b) (invIter b (2^n) (2^a.natAbs.size) n.size) 0

theorem magnitude_runs (M : FastMultiply) (σ : Cmd.Store) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (ha : σ 0 = intBits a) (h1 : σ 1 = intBits b)
    (hz : ∀ r, 2 ≤ r → σ r = []) (T : ℕ)
    (run : ∀ p, argLength p ≤ 2*(a.natAbs.size+b.size)+6 →
      Cmd.Runs M.cleanProgram (operands p) T (resultStore p)) :
    ∃ τ : Cmd.Store, Cmd.Runs (magnitudeCmd M) (inverseState σ a b)
      (400*(a.natAbs.size+b.size+3)+2*T+2) τ ∧
      τ 1 = intBits b ∧ τ 14 = intBits (newtonDiv a.natAbs b).1 ∧
      τ 15 = intBits (newtonDiv a.natAbs b).2 ∧ ∀ i, 16 ≤ i → τ i = [] := by
  let n := a.natAbs.size+b.size
  let s := inverseState σ a b
  let x := invIter b (2^n) (2^a.natAbs.size) n.size
  let u := Function.update s 0 (intBits a.natAbs)
  have hp : Cmd.Runs (.pop 0 ;; .push 0 false) s 2 u := by
    apply (Cmd.Runs.pop.seq Cmd.Runs.push).congr
    have h0 : s 0 = intBits a := by simp [s,inverseState,iterState,prepared,ha]
    rw [Function.update_self,Function.update_idem,h0]
    exact congrArg (Function.update s 0)
      ((show ∀ z : ℕ, false :: natBits z = intBits z by intro z; simp [intBits]) a.natAbs)
  have hs : 0 < (b:ℤ) := by omega
  have hseed : (b:ℤ)*2^a.natAbs.size ≤ 2^n := by
    unfold n
    rw [add_comm,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_size_self b).le) (by positivity)
  have hbs : (b:ℤ) ≤ 2^n := by
    exact_mod_cast (Nat.lt_size_self b).le.trans
      (Nat.pow_le_pow_right (by decide) (show b.size ≤ n by unfold n; omega))
  have has : (a.natAbs:ℤ) < 2^n := by
    exact_mod_cast (Nat.lt_size_self a.natAbs).trans_le
      (Nat.pow_le_pow_right (by decide) (show a.natAbs.size ≤ n by unfold n; omega))
  obtain ⟨hx,hu⟩ := inv_range _ _ _ hs (by positivity) (by positivity) hseed n.size
  have h8 (i) (hi : 8 ≤ i) : u i = [] := by
    simp [u,s,inverseState,iterState,prepared,show i ≠ 0 by omega,show i ≠ 2 by omega,
      show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 7 by omega,hz i (by omega)]
  have h1' : u 1 = intBits b := by simp [u,s,inverseState,iterState,prepared,h1]
  have hf := finish_runs M u n a.natAbs b x (by positivity) has hs hbs hx hu
    (by simp [u]) h1' (by simp [u,s,inverseState,iterState,prepared,n,Nat.size_eq_bits_len,add_comm])
    (by simp [u,s,inverseState,iterState,x,n]) h8 T run
  refine ⟨_, (hp.seq hf).mono (by unfold n; omega), ?_⟩
  · simp only [corrected,finishStore]
    refine ⟨by simp [h1'],by simp [newtonDiv,x,n],by simp [newtonDiv,x,n],?_⟩
    intro i hi
    simp [show i ≠ 14 by omega,show i ≠ 15 by omega,show i ≠ 13 by omega,
      show i ≠ 10 by omega,show i ≠ 9 by omega,show i ≠ 8 by omega,h8 i (by omega)]


def divisionCmd (M : FastMultiply) :=
  reciprocalCmd M ;; Cmd.branch 0 .skip
    (magnitudeCmd M ;; emitPair) (magnitudeCmd M ;; negativeCmd)

theorem post_runs (M : FastMultiply) (σ : Cmd.Store) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (ha : σ 0 = intBits a) (h1 : σ 1 = intBits b)
    (hz : ∀ r, 2 ≤ r → σ r = []) (T : ℕ)
    (run : ∀ p, argLength p ≤ 2*(a.natAbs.size+b.size)+6 →
      Cmd.Runs M.cleanProgram (operands p) T (resultStore p)) :
    ∃ τ : Cmd.Store, Cmd.Runs (Cmd.branch 0 .skip
      (magnitudeCmd M ;; emitPair) (magnitudeCmd M ;; negativeCmd)) (inverseState σ a b)
      (600*(a.natAbs.size+b.size+3)+2*T+1) τ ∧
      τ 20 = intBits (divRem a b).1 ∧ τ 21 = intBits (divRem a b).2 := by
  obtain ⟨s,hm,hb',h14,h15,h16⟩ := magnitude_runs M σ a b hb ha h1 hz T run
  let q := (newtonDiv a.natAbs b).1
  let r := (newtonDiv a.natAbs b).2
  have hp : 0 < (b:ℤ) := by omega
  have he : (a.natAbs:ℤ) = b*q+r ∧ 0 ≤ r ∧ r < b := by
    unfold q r
    rw [newtonDiv_correct _ _ hb]
    exact divRem_spec _ _ hp
  have hq : 0 ≤ q := by by_contra! h; nlinarith
  have hqa : q ≤ (a.natAbs:ℤ) := by nlinarith
  have hqs : q.natAbs.size ≤ a.natAbs.size := Nat.size_le_size (by omega)
  have hrs : r.natAbs.size ≤ b.size := Nat.size_le_size (by omega)
  have h0 : inverseState σ a b 0 = intBits a := by simp [inverseState,iterState,prepared,ha]
  rw [← signedNewton_correct a b hb]
  by_cases hn : a < 0
  · have hnz : r = 0 → 0 < q := by
      intro hr
      by_contra! h
      have : q = 0 := by omega
      rw [this,mul_zero] at he
      omega
    have hg := negative_runs s q r b hq he.2.1 he.2.2 hnz hb' h14 h15 h16
    let z := Function.update s 16 r.natAbs.bits
    refine ⟨if r = 0 then pairOut z (-q) 0 else pairOut z (-q-1) (b-r), Cmd.Runs.branch (T := 600*(a.natAbs.size+b.size+3)+2*T) ?_, ?_⟩
    · rw [h0]
      simp only [intBits,hn,decide_true,Cmd.select]
      apply (hm.seq hg).mono
      have hrn : r.toNat = r.natAbs := by omega
      simp only [negativeTime,argLength,subTime,length_intBits,length_natBits,
        Int.natAbs_natCast,Int.toNat_natCast,hrn]
      omega
    · by_cases h : r = 0
      · simp [signedNewton,hn,show (newtonDiv a.natAbs b).2 = 0 from h,pairOut,q,r]
      · simp [signedNewton,hn,show (newtonDiv a.natAbs b).2 ≠ 0 from h,pairOut,q,r]
  · have hg := emit_runs s q r h14 h15 (by intro i hi; exact h16 i (by omega))
    refine ⟨pairOut s q r, Cmd.Runs.branch (T := 600*(a.natAbs.size+b.size+3)+2*T) ?_, ?_⟩
    · rw [h0]
      simp only [intBits,hn,decide_false,Cmd.select]
      apply (hm.seq hg).mono
      simp only [argLength,length_intBits]
      omega
    · simp [signedNewton,hn,pairOut,q,r]


/-- The output stacks contain the Euclidean quotient and remainder.
The bound includes initialization, all iterations and the signed correction. -/
theorem division_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ (a : ℤ) (b : ℕ), 0 < b → ∀ σ : Cmd.Store,
      σ 0 = intBits a → σ 1 = intBits b → (∀ r, 2 ≤ r → σ r = []) →
      ∃ (T : ℕ) (τ : Cmd.Store), (T:ℝ) ≤ B.soft (a.natAbs.size+b.size) ∧
        Cmd.Runs (divisionCmd M) σ T τ ∧ τ 20 = intBits (a / (b:ℤ)) ∧
        τ 21 = intBits (a % (b:ℤ)) := by
  obtain ⟨A,hA⟩ := reciprocal_soft M
  obtain ⟨D,t,ht⟩ := uniform_mul M
  obtain ⟨C,hC⟩ := width_budget D
  let E := (Budget.unit.scale 2401 (by norm_num)).join (C.scale 2 (by norm_num))
  refine ⟨A.join E,?_⟩
  intro a b hb σ ha h1 hz
  let n := a.natAbs.size+b.size
  have hn : 0 < n := by have := Nat.size_pos.mpr hb; unfold n; omega
  obtain ⟨T,hT,hr⟩ := hA a b hb σ ha h1 hz
  obtain ⟨τ,hp,hq,hm⟩ := post_runs M σ a b hb ha h1 hz _ (ht (2*n+6)).2
  refine ⟨_,τ,?_,hr.seq hp,hq,hm⟩
  rw [Nat.cast_add]
  apply le_trans _ (A.soft_add_le E n)
  apply add_le_add hT
  apply le_trans _ (Budget.soft_add_le _ _ _)
  rw [Budget.soft_scale,Budget.soft_scale,Budget.soft_unit]
  have hmul := (ht (2*n+6)).1.trans (hC n hn)
  have hpos : (1:ℝ) ≤ n := by exact_mod_cast hn
  change ((600*(n+3)+2*t (2*n+6)+1 : ℕ):ℝ) ≤ _
  push_cast
  linarith


namespace Fraction

def neg (x : Fraction) : Fraction := ⟨-x.num,x.den,x.positive⟩
def sub (x y : Fraction) := x.add y.neg

def inv (x : Fraction) (h : x.num ≠ 0) : Fraction :=
  ⟨if x.num < 0 then -(x.den:ℤ) else x.den, x.num.natAbs, by omega⟩

def divide (x y : Fraction) (h : y.num ≠ 0) := x.mul (y.inv h)

theorem sub_value (x y : Fraction) : (x.sub y).value = x.value - y.value := by
  rw [sub,add_value,sub_eq_add_neg]
  simp [neg,value,neg_div]

theorem inv_value (x : Fraction) (h : x.num ≠ 0) :
    (x.inv h).value = x.value⁻¹ := by
  simp only [inv,value,inv_div]
  split
  · rw [show x.num.natAbs = (-x.num).toNat by omega]
    have he : (((-x.num).toNat:ℕ):ℚ) = -(x.num:ℚ) := by
      exact_mod_cast (show ((-x.num).toNat:ℤ) = -x.num by omega)
    rw [he,Int.cast_neg,Int.cast_natCast,neg_div_neg_eq]
  · have he : (x.num.natAbs:ℚ) = (x.num:ℚ) := by
      rw [← Int.cast_natCast,show (x.num.natAbs:ℤ) = x.num by omega]
    rw [he,Int.cast_natCast]

theorem divide_value (x y : Fraction) (h : y.num ≠ 0) :
    (x.divide y h).value = x.value / y.value := by
  rw [divide,mul_value,inv_value,div_eq_mul_inv]

theorem sub_width (x y : Fraction) :
    (x.sub y).width ≤ x.width+y.width+1 := by
  simpa [sub,neg,width] using add_width x y.neg

theorem divide_width (x y : Fraction) (h : y.num ≠ 0) :
    (x.divide y h).width ≤ x.width+y.width := by
  apply (mul_width x (y.inv h)).trans
  have hw : (y.inv h).width = y.width := by
    unfold width inv
    split <;> simp [max_comm]
  rw [hw]

def lower (x : Fraction) (k : ℕ) : Fraction :=
  ⟨floorDiv (x.num*2^k) x.den,2^k,by positivity⟩

def upper (x : Fraction) (k : ℕ) : Fraction :=
  ⟨ceilDiv (x.num*2^k) x.den,2^k,by positivity⟩

theorem outward (x : Fraction) (k : ℕ) :
    (x.lower k).value ≤ x.value ∧ x.value ≤ (x.upper k).value ∧
    (x.upper k).value - (x.lower k).value ≤ 1/(2:ℚ)^k := by
  have hd : 0 < (x.den:ℤ) := by exact_mod_cast x.positive
  have hq : 0 < (x.den:ℚ) := by exact_mod_cast x.positive
  have hl := floor_bounds (x.num*2^k) x.den hd
  have hu := ceil_bounds (x.num*2^k) x.den hd
  have hw : (x.upper k).num - (x.lower k).num ≤ 1 := by
    simp only [upper,lower]
    by_contra! h
    nlinarith
  have hs : 0 < (2:ℚ)^k := by positivity
  refine ⟨?_,?_,?_⟩
  · simp only [lower,value,Nat.cast_pow,Nat.cast_ofNat]
    rw [div_le_div_iff₀ hs hq,mul_comm _ (x.den:ℚ)]
    exact_mod_cast hl.1
  · simp only [upper,value,Nat.cast_pow,Nat.cast_ofNat]
    rw [div_le_div_iff₀ hq hs,mul_comm _ (x.den:ℚ)]
    exact_mod_cast hu.2
  · unfold value
    rw [show (x.upper k).den = 2^k by rfl,show (x.lower k).den = 2^k by rfl,
      ← sub_div,Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ hs.le
    exact_mod_cast hw


theorem outward_width (x : Fraction) (k : ℕ) :
    (x.lower k).width ≤ x.width+k+1 ∧ (x.upper k).width ≤ x.width+k+1 := by
  have hpow : (2^k : ℕ).size ≤ k+1 :=
    Nat.size_le.mpr (pow_lt_pow_right₀ (by decide) (by omega))
  have hq (z : ℤ) : (floorDiv z x.den).natAbs.size ≤ z.natAbs.size := by
    have ht := (signedNewton_size z x.den x.positive).1
    rw [signedNewton_correct _ _ x.positive] at ht
    exact ht
  have hmul : (x.num*2^k).natAbs.size ≤ x.width+k+1 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    have ht := product_size x.num.natAbs (2^k)
    change (x.num.natAbs*2^k).size ≤ _
    unfold width
    omega
  have hl := (hq (x.num*2^k)).trans hmul
  have hu := hq (-(x.num*2^k))
  rw [Int.natAbs_neg] at hu
  have hden : (2^k : ℕ).size ≤ x.width+k+1 := by omega
  exact ⟨max_le hl hden, max_le (by
    change (-floorDiv (-(x.num*2^k)) x.den).natAbs.size ≤ _
    rw [Int.natAbs_neg]
    exact hu.trans hmul) hden⟩

end Fraction

namespace Fraction

def pairWidth (x y : Fraction) := x.width+y.width+4

theorem args_free (x y : Fraction) (r : ℕ) (h : 4 ≤ r) : x.args y r = [] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

theorem component_width (x y : Fraction) (a b : ℤ)
    (ha : a.natAbs.size ≤ x.width) (hb : b.natAbs.size ≤ y.width) :
    argLength (a,b) ≤ pairWidth x y ∧ (intBits (a*b)).length ≤ pairWidth x y := by
  have := product_size a.natAbs b.natAbs
  simp only [pairWidth,argLength,length_intBits,Int.natAbs_mul]
  omega

def combineCmd (M : FastMultiply) (minus : Bool) :=
  M.call 0 3 4 ;; M.call 1 2 5 ;; M.call 2 3 6 ;;
    wordCall (Multiply.Stack.arithCmd minus) 4 5 7

def combined (x y : Fraction) (minus : Bool) :=
  let z := if minus then x.sub y else x.add y
  Function.update (Function.update (Function.update (Function.update (x.args y)
    4 (intBits (x.num*y.den))) 5 (intBits (y.num*x.den))) 6 (intBits z.den)) 7 (intBits z.num)

theorem combine_runs (M : FastMultiply) (minus : Bool) (x y : Fraction) (T : ℕ)
    (h : ∀ p, argLength p ≤ pairWidth x y →
      Cmd.Runs M.cleanProgram (operands p) T (resultStore p)) :
    Cmd.Runs (combineCmd M minus) (x.args y) (600*pairWidth x y+3*T) (combined x y minus) := by
  have ⟨ha,hla⟩ := component_width x y x.num y.den (le_max_left _ _)
    (by rw [Int.natAbs_natCast]; exact le_max_right _ _)
  have ⟨hb,hlb⟩ := component_width y x y.num x.den (le_max_left _ _)
    (by rw [Int.natAbs_natCast]; exact le_max_right _ _)
  rw [show pairWidth y x = pairWidth x y by unfold pairWidth; omega] at hb hlb
  have hd := (component_width x y x.den y.den
    (by rw [Int.natAbs_natCast]; exact le_max_right _ _)
    (by rw [Int.natAbs_natCast]; exact le_max_right _ _)).1
  let a : ℤ := x.num*y.den
  let b : ℤ := y.num*x.den
  let s := Function.update (x.args y) 4 (intBits a)
  let t := Function.update s 5 (intBits b)
  let u := Function.update t 6 (intBits ((x.den:ℤ)*y.den))
  have hs (r) (hr : 5 ≤ r) : s r = [] := by
    simp [s,show r ≠ 4 by omega,args_free x y r (by omega)]
  have ht (r) (hr : 6 ≤ r) : t r = [] := by
    simp [t,show r ≠ 5 by omega,hs r (by omega)]
  have hu (r) (hr : 7 ≤ r) : u r = [] := by
    simp [u,show r ≠ 6 by omega,ht r (by omega)]
  have h4 := M.call_runs (x.num,y.den) T (h _ ha) (x.args y) 0 3 4
    (by decide) (by decide) rfl rfl (args_free x y)
  have h5 := M.call_runs (y.num,x.den) T (h _ hb) s 1 2 5 (by decide) (by decide) rfl rfl hs
  have h6 := M.call_runs (x.den,y.den) T (h _ hd) t 2 3 6 (by decide) (by decide) rfl rfl ht
  have h7 := arith_call minus a b u 4 5 7 (by decide) (by decide) rfl rfl hu
  apply ((h4.seq (h5.seq (h6.seq h7))).mono ?_).congr
  · cases minus <;> simp [combined,sub,add,neg,u,t,s,a,b,sub_eq_add_neg]
  · have hl : argLength (a,b) ≤ 2*pairWidth x y := by
      simp only [argLength,a,b]; omega
    have hp : 4 ≤ pairWidth x y := by unfold pairWidth; omega
    omega

theorem combine_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ (minus : Bool) (x y : Fraction), ∃ T : ℕ,
      (T:ℝ) ≤ B.soft (pairWidth x y) ∧
      Cmd.Runs (combineCmd M minus) (x.args y) T (combined x y minus) := by
  obtain ⟨D,t,h⟩ := uniform_mul M
  refine ⟨(Budget.unit.scale 600 (by norm_num)).join (D.scale 3 (by norm_num)),?_⟩
  intro minus x y
  refine ⟨_,?_,combine_runs M minus x y _ (h _).2⟩
  apply le_trans _ (Budget.soft_add_le _ _ _)
  rw [Budget.soft_scale,Budget.soft_unit,Budget.soft_scale]
  push_cast
  linarith [(h (pairWidth x y)).1]

end Fraction


namespace Fraction

/-- Exchange the numerator and denominator by renaming the multiplication
program. Move the sign first so that the denominator stays positive. -/
def swapDen : ℕ ≃ ℕ := Equiv.swap 1 3

def invertSign : Cmd :=
  .branch 1 .skip .skip (.pop 1 ;; .push 1 false ;; .pop 3 ;; .push 3 true)

def divideCmd (M : FastMultiply) := invertSign ;; (mulCmd M).rename swapDen

theorem swap_read (σ τ : Cmd.Store) (r : ℕ) :
    Cmd.graft swapDen σ τ r = σ (swapDen r) := by
  have h := Cmd.graft_apply swapDen.injective σ τ (swapDen r)
  rwa [show swapDen (swapDen r) = r by simp [swapDen]] at h

theorem invert_runs (x y : Fraction) (h : y.num ≠ 0) :
    Cmd.Runs invertSign (x.args y) 5
      (Cmd.graft swapDen (x.args (y.inv h)) (x.args y)) := by
  apply Cmd.Runs.branch (T := 4)
  have h1 : x.args y 1 = decide (y.num < 0) :: natBits y.num.natAbs := rfl
  rw [h1]
  by_cases hn : y.num < 0
  · simp only [hn,decide_true,Cmd.select]
    apply (Cmd.Runs.pop.seq (Cmd.Runs.push.seq (Cmd.Runs.pop.seq Cmd.Runs.push))).congr
    funext r
    rw [swap_read]
    match r with
    | 0 => rfl
    | 1 => simp [args,inv,swapDen,intBits,hn,abs_of_neg hn,hn.le]
    | 2 => rfl
    | 3 => simp [args,inv,swapDen,intBits,hn,y.positive]
    | k+4 =>
      have hk : swapDen (k+4) = k+4 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      simp [hk,args]
  · simp only [hn,decide_false,Cmd.select]
    apply (Cmd.Runs.skip.mono (by decide : 0 ≤ 4)).congr
    funext r
    rw [swap_read]
    match r with
    | 0 => rfl
    | 1 =>
      have he : (y.num.natAbs:ℤ) = y.num := by omega
      simp only [show swapDen 1 = 3 by decide, args, inv, he]
    | 2 => rfl
    | 3 => simp [args,inv,swapDen,hn]
    | k+4 =>
      rw [show swapDen (k+4) = k+4 from Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rfl

theorem divide_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ (x y : Fraction) (h : y.num ≠ 0), ∃ (T : ℕ) (τ : Cmd.Store),
      (T:ℝ) ≤ B.soft (pairWidth x y) ∧ Cmd.Runs (divideCmd M) (x.args y) T τ ∧
      τ 4 = intBits (x.divide y h).num ∧ τ 5 = intBits (x.divide y h).den := by
  obtain ⟨D,hd⟩ := mulCmd_soft M
  refine ⟨(Budget.unit.scale 5 (by norm_num)).join D,?_⟩
  intro x y h
  obtain ⟨T,hT,hr⟩ := hd x (y.inv h)
  have hw : (y.inv h).width = y.width := by
    unfold width inv
    split <;> simp [max_comm]
  rw [hw] at hT
  have hrun := (invert_runs x y h).seq (hr.rename swapDen.injective (x.args y))
  refine ⟨_,_,?_,hrun,?_,?_⟩
  · apply le_trans _ (Budget.soft_add_le _ _ _)
    rw [Budget.soft_scale,Budget.soft_unit,Nat.cast_add]
    have hl : (1:ℝ) ≤ pairWidth x y := by
      exact_mod_cast (show 1 ≤ pairWidth x y by unfold pairWidth; omega)
    change (T:ℝ) ≤ D.soft (pairWidth x y) at hT
    norm_num
    linarith
  · rw [swap_read,show swapDen 4 = 4 by decide]; rfl
  · rw [swap_read,show swapDen 5 = 5 by decide]; rfl

end Fraction


/-- Change sign in place, preserving the canonical positive encoding of zero. -/
def flipSign (r : ℕ) : Cmd :=
  .branch r .skip
    (.pop r ;; unpad r ;; .branch r (.push r false ;; .push r false)
      (.push r true) (.push r true))
    (.pop r ;; .push r false)

theorem flip_runs (σ : Cmd.Store) (r : ℕ) (a : ℤ) (h : σ r = intBits a) :
    Cmd.Runs (flipSign r) σ 9 (Function.update σ r (intBits (-a))) := by
  have hp := Cmd.Runs.pop (σ := σ) (r := r)
  rw [h,show (intBits a).tail = natBits a.natAbs by rfl] at hp
  apply Cmd.Runs.branch (T := 8)
  rw [h]
  by_cases hn : a < 0
  · simp only [intBits,hn,decide_true,Cmd.select]
    apply ((hp.seq (Cmd.Runs.push (r := r) (a := false))).mono (by decide)).congr
    rw [Function.update_self,Function.update_idem]
    simp [not_lt.mpr hn.le]
  · simp only [intBits,hn,decide_false,Cmd.select]
    have hu := unpad_runs (Function.update σ r (natBits a.natAbs)) r a.natAbs
      (Function.update_self _ _ _)
    rw [Function.update_idem] at hu
    apply hp.seq (T := 7)
    apply hu.seq (T := 3)
    apply Cmd.Runs.branch (T := 2)
    rw [Function.update_self]
    by_cases hz : a = 0
    · subst a
      apply (Cmd.Runs.push.seq Cmd.Runs.push).congr
      simp [natBits]
    · have hpos : 0 < a := by omega
      have hg := Cmd.Runs.push (σ := Function.update σ r a.natAbs.bits) (r := r) (a := true)
      rw [Function.update_self,Function.update_idem] at hg
      have he : intBits (-a) = true :: a.natAbs.bits := by
        simp [intBits,hpos,natBits,hz]
      change Cmd.Runs _ _ _ (Function.update σ r (intBits (-a)))
      rw [he]
      cases hw : a.natAbs.bits with
      | nil =>
        have hv := value_bits a.natAbs
        rw [hw] at hv
        change 0 = a.natAbs at hv
        omega
      | cons x xs =>
        rw [hw] at hg
        cases x <;> exact hg.mono (by decide)


def roundCmd (M : FastMultiply) (up : Bool) :=
  if up then flipSign 0 ;; divisionCmd M ;; flipSign 20 else divisionCmd M

theorem round_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ (up : Bool) (a : ℤ) (b : ℕ), 0 < b → ∀ σ : Cmd.Store,
      σ 0 = intBits a → σ 1 = intBits b → (∀ r, 2 ≤ r → σ r = []) →
      ∃ (T : ℕ) (τ : Cmd.Store), (T:ℝ) ≤ B.soft (a.natAbs.size+b.size) ∧
        Cmd.Runs (roundCmd M up) σ T τ ∧
        τ 20 = intBits (if up then ceilDiv a b else floorDiv a b) := by
  obtain ⟨D,hd⟩ := division_soft M
  let C := Budget.unit.scale 18 (by norm_num)
  refine ⟨C.join D,?_⟩
  intro up a b hb σ h0 h1 hz
  cases up with
  | false =>
    obtain ⟨T,τ,ht,hr,hq,_⟩ := hd a b hb σ h0 h1 hz
    exact ⟨T,τ,ht.trans (C.soft_le_join_right D _),hr,hq⟩
  | true =>
    let s := Function.update σ 0 (intBits (-a))
    obtain ⟨T,τ,ht,hr,hq,_⟩ := hd (-a) b hb s (by simp [s]) (by simp [s,h1])
      (by intro i hi; simp [s,show i ≠ 0 by omega,hz i hi])
    rw [Int.natAbs_neg] at ht
    have h := (flip_runs σ 0 a h0).seq (hr.seq (flip_runs τ 20 _ hq))
    refine ⟨_,_,?_,h,Function.update_self _ _ _⟩
    apply le_trans _ (C.soft_add_le D _)
    unfold C
    rw [Budget.soft_scale,Budget.soft_unit]
    have hl : (1:ℝ) ≤ ↑(a.natAbs.size+b.size : ℕ) := by
      exact_mod_cast (show 1 ≤ a.natAbs.size+b.size by have := Nat.size_pos.mpr hb; omega)
    rw [Nat.cast_add 9,Nat.cast_add T]
    norm_num at ht hl ⊢
    linarith


namespace Fraction

/-- Input registers 0,1 hold the fraction. Register 2 is a unary precision k.
The power of two in 3 is retained as the output denominator. -/
def gridCmd (M : FastMultiply) (up : Bool) :=
  makePower 2 3 4 ;; M.call 0 3 4 ;; Cmd.copy 1 5 6 ;;
    (roundCmd M up).rename (fun r => 4+r)

def gridLength (x : Fraction) (k : ℕ) := 2*x.width+k+6

theorem grid_soft (M : FastMultiply) :
    ∃ B : Budget, ∀ (up : Bool) (x : Fraction) (k : ℕ) (σ : Cmd.Store),
      σ 0 = intBits x.num → σ 1 = intBits x.den → (σ 2).length = k →
      (∀ r, 3 ≤ r → σ r = []) →
      ∃ (T : ℕ) (τ : Cmd.Store), (T:ℝ) ≤ B.soft (gridLength x k) ∧
        Cmd.Runs (gridCmd M up) σ T τ ∧
        τ 24 = intBits (if up then (x.upper k).num else (x.lower k).num) ∧
        τ 3 = intBits ((2:ℤ)^k) := by
  obtain ⟨D,t,ht⟩ := uniform_mul M
  obtain ⟨C,hc⟩ := round_soft M
  let A := Budget.unit.scale 40 (by norm_num)
  refine ⟨(A.join D).join C,?_⟩
  intro up x k σ h0 h1 h2 hz
  let L := gridLength x k
  let a := x.num*2^k
  let p : ℤ × ℤ := (x.num,2^k)
  have hw : argLength p ≤ L := by
    unfold p argLength L gridLength width
    simp only [length_intBits, Int.natAbs_pow]
    have hp : (2^k : ℕ).size ≤ k+1 :=
      Nat.size_le.mpr (pow_lt_pow_right₀ (by decide) (by omega))
    change 1 + max 1 x.num.natAbs.size + (1 + max 1 (2^k : ℕ).size) ≤ _
    omega
  have hd : (intBits x.den).length ≤ L := by
    simp only [L,gridLength,width,length_intBits,Int.natAbs_natCast]
    omega
  have hw' : a.natAbs.size+x.den.size ≤ L := by
    unfold a L gridLength width
    rw [Int.natAbs_mul,Int.natAbs_pow]
    have hp : (2^k : ℕ).size ≤ k+1 :=
      Nat.size_le.mpr (pow_lt_pow_right₀ (by decide) (by omega))
    have hm := product_size x.num.natAbs (2^k)
    change (x.num.natAbs*2^k).size+x.den.size ≤ _
    omega
  have hp := power_runs σ 2 3 4 (by decide) (by decide) (by decide)
    (hz 3 le_rfl) (hz 4 (by decide))
  rw [h2] at hp
  let s := Function.update σ 3 (intBits ((2:ℤ)^k))
  let u := Function.update s 4 (intBits a)
  have hs (r) (hr : 4 ≤ r) : s r = [] := by
    simp [s,show r ≠ 3 by omega,hz r (by omega)]
  have hu (r) (hr : 5 ≤ r) : u r = [] := by
    simp [u,show r ≠ 4 by omega,hs r (by omega)]
  have hm := M.call_runs p _ ((ht L).2 p hw) s 0 3 4 (by decide) (by decide)
    (by simp [p,s,h0]) (by simp [p,s]) hs
  have cp := Cmd.copy_runs (a := 1) (b := 5) (t := 6) (by decide) (by decide)
    (by decide) u (hu 6 (by decide))
  rw [show u 1 = intBits x.den by simp [u,s,h1],hu 5 le_rfl,List.append_nil] at cp
  let v := Function.update u 5 (intBits x.den)
  let input := fun r => v (4+r)
  obtain ⟨T,τ,hT,hr,hq⟩ := hc up a x.den x.positive input (by simp [input,v,u])
    (by simp [input,v]) (by intro r hr; simp [input,v,show 4+r ≠ 5 by omega,hu (4+r) (by omega)])
  have hf : Function.Injective (fun r : ℕ => 4+r) := fun _ _ => Nat.add_left_cancel
  have hg := hr.rename hf v
  have he : Cmd.graft (fun r => 4+r) input v = v := by
    funext r
    rw [graft_block]
    split
    · rfl
    · unfold input; rw [Nat.add_sub_of_le (by omega)]
  rw [he] at hg
  refine ⟨_,_,?_,hp.seq (hm.seq (cp.seq hg)),?_,?_⟩
  · apply le_trans _ ((A.join D).soft_add_le C L)
    apply le_trans _ (add_le_add (A.soft_add_le D L) (hT.trans (C.soft_mono hw')))
    unfold A
    rw [Budget.soft_scale,Budget.soft_unit]
    have hlin : 12*k+5+9*argLength p+4+9*(intBits x.den).length+2 ≤ 40*L := by
      have : k+6 ≤ L := by unfold L gridLength; omega
      omega
    have hh : ((12*k+5+9*argLength p+4+9*(intBits x.den).length+2:ℕ):ℝ) ≤ 40*L :=
      by exact_mod_cast hlin
    push_cast at hh ⊢
    linarith [(ht L).1]
  · rw [graft_block]
    exact hq
  · rw [graft_block]
    simp [v,u,s]

end Fraction


/-- Restore the two output registers and clear all other stacks. -/
def pairStore (x y : List Bool) : Cmd.Store := fun r =>
  if r = 0 then x else if r = 1 then y else []

def collect (op : Cmd) (i j : ℕ) : Cmd :=
  let k := max 4 (max (max i j) (lastWrite op))
  op ;; Cmd.clear 0 ;; Cmd.clear 1 ;; Cmd.copy i 0 (k+1) ;;
    Cmd.copy j 1 (k+1) ;; (eraseWork k).rename (fun r => 1+r)

theorem collect_runs (op : Cmd) (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (σ τ : Cmd.Store) (L T : ℕ) (hL : ∀ r, (σ r).length ≤ L)
    (hz : ∀ r, 4 ≤ r → σ r = []) (h : Cmd.Runs op σ T τ) :
    Cmd.Runs (collect op i j) σ
      ((30+2*max 4 (max (max i j) (lastWrite op)))*(L+T+1)) (pairStore (τ i) (τ j)) := by
  let k := max 4 (max (max i j) (lastWrite op))
  have hl (r) : (τ r).length ≤ L+T := (h.length_le r).trans (Nat.add_le_add_right (hL r) _)
  have ht (r) (hr : k < r) : τ r = [] := by
    obtain ⟨_,_,he⟩ := h
    unfold k at hr
    rw [outside he (by omega),hz r (by omega)]
  let s := Function.update (Function.update τ 0 []) 1 []
  let u := Function.update s 0 (τ i)
  let v := Function.update u 1 (τ j)
  have hk : 4 ≤ k := le_max_left _ _
  have cp (r : ℕ) (hr : 2 ≤ r) (a : ℕ) (ha : a < 2)
      (w : Cmd.Store) (hw : ∀ l, 2 ≤ l → w l = τ l) (he : w a = [])
      (hrk : r ≤ k) :
      Cmd.Runs (Cmd.copy r a (k+1)) w (9*(τ r).length+2)
        (Function.update w a (τ r)) := by
    have hc := Cmd.copy_runs (a := r) (b := a) (t := k+1) (by omega) (by omega)
      (by omega) w (by rw [hw _ (by omega),ht _ (by omega)])
    rw [hw _ hr,he,List.append_nil] at hc
    exact hc
  have hs (r) (hr : 2 ≤ r) : s r = τ r := by
    simp [s,show r ≠ 0 by omega,show r ≠ 1 by omega]
  have hu (r) (hr : 2 ≤ r) : u r = τ r := by
    simp [u,show r ≠ 0 by omega,hs r hr]
  have hv (r) (hr : 2 ≤ r) : v r = τ r := by
    simp [v,show r ≠ 1 by omega,hu r hr]
  let w := fun r => v (1+r)
  have hw (r) : (w r).length ≤ L+T := by
    cases r with
    | zero => simpa [w,v] using hl j
    | succ r => unfold w; rw [hv _ (by omega)]; exact hl _
  have hf : Function.Injective (fun r : ℕ => 1+r) := fun _ _ => Nat.add_left_cancel
  have he := (erase_runs w k _ hw).rename hf v
  have hg : Cmd.graft (fun r => 1+r) w v = v := by
    funext r
    rw [graft_block]
    split
    · rfl
    · unfold w; rw [Nat.add_sub_of_le (by omega)]
  rw [hg] at he
  have ho : Cmd.graft (fun r => 1+r) (erased w k) v = pairStore (τ i) (τ j) := by
    funext r
    rw [graft_block]
    match r with
    | 0 => simp [v,u,pairStore]
    | 1 => simp [erased,w,v,pairStore]
    | r+2 =>
      simp only [show ¬ r+2 < 1 by omega,ite_false,erased,w,
        Nat.add_sub_of_le (show 1 ≤ r+2 by omega)]
      split
      · rw [hv _ (by omega),ht _ (by omega)]; rfl
      · rfl
  rw [ho] at he
  have c0 := Cmd.clear_runs 0 τ
  have c1 := Cmd.clear_runs 1 (Function.update τ 0 [])
  rw [Function.update_of_ne (by decide : (1:ℕ) ≠ 0)] at c1
  have ci := cp i hi 0 (by decide) s hs (by simp [s]) (by unfold k; omega)
  have cj := cp j hj 1 (by decide) u hu (by simp [u,s]) (by unfold k; omega)
  apply (h.seq (c0.seq (c1.seq (ci.seq (cj.seq he))))).mono
  change _ ≤ (30+2*k)*(L+T+1)
  have := hl 0
  have := hl 1
  have := hl i
  have := hl j
  nlinarith


theorem collect_affordable {ι : Type} (op : Cmd) (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (L : ι → ℕ) (input out : ι → Cmd.Store) (D : Budget)
    (hl : ∀ a r, (input a r).length ≤ L a)
    (hz : ∀ a r, 4 ≤ r → input a r = [])
    (hr : ∀ a, ∃ (T : ℕ) (τ : Cmd.Store), (T:ℝ) ≤ D.soft (L a) ∧
      Cmd.Runs op (input a) T τ ∧ pairStore (τ i) (τ j) = out a) :
    Cmd.Affordable (collect op i j) L (fun _ => 1) input out := by
  let K := 30+2*max 4 (max (max i j) (lastWrite op))
  have hp : (0:ℝ) < K := by unfold K; positivity
  refine ⟨0,(Budget.unit.join D).scale K hp,?_⟩
  intro a
  obtain ⟨T,τ,ht,h,he⟩ := hr a
  refine ⟨_,?_,(collect_runs op i j hi hj _ _ _ _ (hl a) (hz a) h).congr he⟩
  rw [pow_zero,one_mul,Budget.soft_scale,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_trans _ (Budget.soft_add_le _ _ _)
  rw [Budget.soft_unit]
  push_cast
  linarith [ht.trans (D.soft_mono (show L a ≤ L a+1 by omega))]

namespace Fraction

def bits (x : Fraction) := (intBits x.num).length + (intBits x.den).length
def store (x : Fraction) := pairStore (intBits x.num) (intBits x.den)
def pairInput (p : Fraction × Fraction) : Cmd.Store :=
  fun r => if r < 2 then p.1.store r else p.2.store (r-2)
def pairLength (p : Fraction × Fraction) := p.1.bits+p.2.bits
def ordered (op : Cmd) := op.rename (Equiv.swap 1 2)

theorem ordered_runs (op : Cmd) (p : Fraction × Fraction) (z : Fraction)
    (i j T : ℕ) (hi : 4 ≤ i) (hj : 4 ≤ j) (τ : Cmd.Store)
    (h : Cmd.Runs op (p.1.args p.2) T τ)
    (hx : τ i = intBits z.num) (hy : τ j = intBits z.den) :
    ∃ u, Cmd.Runs (ordered op) (pairInput p) T u ∧ pairStore (u i) (u j) = z.store := by
  let f := Equiv.swap (1:ℕ) 2
  have hg (σ : Cmd.Store) (r : ℕ) : Cmd.graft f σ (pairInput p) r = σ (f r) := by
    have he := Cmd.graft_apply f.injective σ (pairInput p) (f r)
    rwa [show f (f r) = r by simp [f]] at he
  have he : Cmd.graft f (p.1.args p.2) (pairInput p) = pairInput p := by
    funext r
    rw [hg]
    match r with
    | 0 | 1 | 2 | 3 => rfl
    | r+4 =>
      rw [show f (r+4) = r+4 from Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [pairInput,store,pairStore,args]
  have hr := h.rename f.injective (pairInput p)
  rw [he] at hr
  refine ⟨_,hr,?_⟩
  rw [hg,hg,show f i = i from Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
    show f j = j from Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),hx,hy]
  rfl

theorem pair_size (p : Fraction × Fraction) :
    p.1.pairWidth p.2 ≤ pairLength p ∧
    (∀ r, (pairInput p r).length ≤ pairLength p) ∧
    (∀ r, 4 ≤ r → pairInput p r = []) := by
  simp only [pairWidth,width,pairLength,bits,pairInput,store,pairStore,length_intBits,
    Int.natAbs_natCast]
  refine ⟨by omega,?_,?_⟩
  · intro r
    split_ifs <;> simp only [length_intBits,Int.natAbs_natCast,List.length_nil] <;> omega
  · intro r hr; split_ifs <;> first | rfl | omega

end Fraction

namespace Fraction

theorem export_binary (op : Cmd) (z : Fraction × Fraction → Fraction)
    (i j : ℕ) (hi : 4 ≤ i) (hj : 4 ≤ j) (B : Budget)
    (h : ∀ p : Fraction × Fraction, ∃ (T : ℕ) (τ : Cmd.Store),
      (T:ℝ) ≤ B.soft (p.1.pairWidth p.2) ∧ Cmd.Runs op (p.1.args p.2) T τ ∧
      τ i = intBits (z p).num ∧ τ j = intBits (z p).den) :
    Cmd.Affordable (collect (ordered op) i j) pairLength (fun _ => 1)
      pairInput (fun p => (z p).store) := by
  apply collect_affordable _ _ _ (by omega) (by omega) _ _ _ B
    (fun p => (pair_size p).2.1) (fun p => (pair_size p).2.2)
  intro p
  obtain ⟨T,τ,ht,hr,hx,hy⟩ := h p
  obtain ⟨u,hu,he⟩ := ordered_runs op p (z p) i j T hi hj τ hr hx hy
  exact ⟨T,u,ht.trans (B.soft_mono (pair_size p).1),hu,he⟩

theorem mul_affordable (M : FastMultiply) :
    Cmd.Affordable (collect (ordered (mulCmd M)) 4 5) pairLength (fun _ => 1)
      pairInput (fun p => (p.1.mul p.2).store) := by
  obtain ⟨B,h⟩ := mulCmd_soft M
  apply export_binary _ (fun p => p.1.mul p.2) _ _ (by decide) (by decide) B
  intro p
  obtain ⟨T,ht,hr⟩ := h p.1 p.2
  exact ⟨T,_,ht,hr,rfl,rfl⟩

theorem combine_affordable (M : FastMultiply) (minus : Bool) :
    Cmd.Affordable (collect (ordered (combineCmd M minus)) 7 6) pairLength (fun _ => 1)
      pairInput (fun p => (if minus then p.1.sub p.2 else p.1.add p.2).store) := by
  obtain ⟨B,h⟩ := combine_soft M
  apply export_binary _ (fun p => if minus then p.1.sub p.2 else p.1.add p.2) _ _
    (by decide) (by decide) B
  intro p
  obtain ⟨T,ht,hr⟩ := h minus p.1 p.2
  exact ⟨T,_,ht,hr,rfl,rfl⟩


def roundClean (M : FastMultiply) (up : Bool) :=
  collect (roundCmd M up ;; Cmd.clear 21) 20 21

theorem round_affordable (M : FastMultiply) (up : Bool) :
    Cmd.Affordable (roundClean M up) bits (fun _ => 1) store
      (fun x => wordResult (intBits
        (if up then ceilDiv x.num x.den else floorDiv x.num x.den))) := by
  obtain ⟨D,hd⟩ := round_soft M
  let B := (D.scale 3 (by norm_num)).join Budget.unit
  apply collect_affordable _ _ _ (by decide) (by decide) _ _ _ B
  · intro x r; unfold store pairStore bits; split_ifs <;> simp
  · intro x r hr; simp [store,pairStore,show r ≠ 0 by omega,show r ≠ 1 by omega]
  intro x
  have hz (r) (hr : 2 ≤ r) : x.store r = [] := by
    simp [store,pairStore,show r ≠ 0 by omega,show r ≠ 1 by omega]
  obtain ⟨T,τ,ht,hr,hq⟩ := hd up x.num x.den x.positive x.store rfl rfl hz
  refine ⟨_,_,?_,hr.seq (Cmd.clear_runs 21 τ),?_⟩
  · have hl := hr.length_le 21
    rw [hz _ (by decide),List.length_nil,zero_add] at hl
    have hn : x.num.natAbs.size+x.den.size ≤ x.bits := by
      simp only [bits,length_intBits,Int.natAbs_natCast]; omega
    have hp : 1 ≤ x.bits := by simp only [bits,length_intBits]; omega
    apply le_trans _ (Budget.soft_add_le _ _ _)
    rw [Budget.soft_scale,Budget.soft_unit]
    have hnat : T+(2*(τ 21).length+1) ≤ 3*T+x.bits := by omega
    apply le_trans (Nat.cast_le.mpr hnat)
    push_cast
    linarith [ht.trans (D.soft_mono hn)]
  · funext r
    simp [pairStore,wordResult,hq]

end Fraction


namespace Fraction

abbrev DivArgs := {p : Fraction × Fraction // p.2.num ≠ 0}

theorem divide_affordable (M : FastMultiply) :
    Cmd.Affordable (collect (ordered (divideCmd M)) 4 5) (fun z : DivArgs => pairLength z.val)
      (fun _ => 1) (fun z => pairInput z.val)
      (fun z => (z.val.1.divide z.val.2 z.property).store) := by
  obtain ⟨B,h⟩ := divide_soft M
  refine collect_affordable (ι := DivArgs) (ordered (divideCmd M)) 4 5 (by decide) (by decide)
    (fun z => pairLength z.val) (fun z => pairInput z.val)
    (fun z => (z.val.1.divide z.val.2 z.property).store) B
    (fun z => (pair_size z.val).2.1) (fun z => (pair_size z.val).2.2) ?_
  intro z
  obtain ⟨T,τ,ht,hr,hx,hy⟩ := h z.val.1 z.val.2 z.property
  obtain ⟨u,hu,he⟩ := ordered_runs (divideCmd M) z.val (z.val.1.divide z.val.2 z.property)
    4 5 T (by decide) (by decide) τ hr hx hy
  exact ⟨T,u,ht.trans (B.soft_mono (pair_size z.val).1),hu,he⟩

theorem bits_bounds (x : Fraction) :
    x.width+3 ≤ x.bits ∧ x.bits ≤ 2*x.width+2 := by
  have := Nat.size_pos.mpr x.positive
  simp only [bits,width,length_intBits,Int.natAbs_natCast]
  omega

theorem binary_bits (x y z : Fraction) (h : z.width ≤ x.width+y.width+1) :
    z.bits ≤ 2*(x.bits+y.bits) := by
  have := x.bits_bounds
  have := y.bits_bounds
  have := z.bits_bounds
  omega

theorem arithmetic_bits (x y : Fraction) :
    (x.add y).bits ≤ 2*(x.bits+y.bits) ∧ (x.sub y).bits ≤ 2*(x.bits+y.bits) ∧
    (x.mul y).bits ≤ 2*(x.bits+y.bits) ∧
    ∀ h : y.num ≠ 0, (x.divide y h).bits ≤ 2*(x.bits+y.bits) := by
  exact ⟨binary_bits x y _ (add_width x y), binary_bits x y _ (sub_width x y),
    binary_bits x y _ ((mul_width x y).trans (Nat.le_succ _)),
    fun h => binary_bits x y _ ((divide_width x y h).trans (Nat.le_succ _))⟩

theorem round_bits (x : Fraction) (up : Bool) :
    (intBits (if up then ceilDiv x.num x.den else floorDiv x.num x.den)).length ≤
      (intBits x.num).length := by
  have h (a : ℤ) : (floorDiv a x.den).natAbs.size ≤ a.natAbs.size := by
    have hh := (signedNewton_size a x.den x.positive).1
    rw [signedNewton_correct _ _ x.positive] at hh
    exact hh
  have hn := h (-x.num)
  rw [Int.natAbs_neg] at hn
  have hp := h x.num
  cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true,length_intBits,
    show ceilDiv x.num x.den = -floorDiv (-x.num) x.den by rfl,Int.natAbs_neg] <;> omega

end Fraction


/-! ## Concrete programs using the verified EXT-07 machine -/

/-- The signed stack layout and the input length agree definitionally with EXT-07. -/
def fastMultiply : FastMultiply where
  program := Multiply.program
  output := Multiply.output
  correct := Multiply.correct
  affordable := Multiply.affordable

/-- Inputs are the signed numerator and positive denominator. Collect the
Euclidean quotient and remainder in stacks 0 and 1, clearing all other stacks. -/
def program := collect (divisionCmd fastMultiply) 20 21

def quotientStore (x : Fraction) :=
  pairStore (intBits (x.num / (x.den:ℤ))) (intBits (x.num % (x.den:ℤ)))

theorem program_affordable :
    Cmd.Affordable program Fraction.bits (fun _ => 1) Fraction.store quotientStore := by
  obtain ⟨B,h⟩ := division_soft fastMultiply
  apply collect_affordable _ _ _ (by decide) (by decide) _ _ _ B
  · intro x r; unfold Fraction.store pairStore Fraction.bits; split_ifs <;> simp
  · intro x r hr; simp [Fraction.store,pairStore,show r ≠ 0 by omega,show r ≠ 1 by omega]
  intro x
  have hz (r : ℕ) (hr : 2 ≤ r) : x.store r = [] := by
    simp [Fraction.store,pairStore,show r ≠ 0 by omega,show r ≠ 1 by omega]
  obtain ⟨T,τ,ht,hr,hq,hm⟩ := h x.num x.den x.positive x.store rfl rfl hz
  have hl : x.num.natAbs.size+x.den.size ≤ x.bits := by
    simp only [Fraction.bits,length_intBits,Int.natAbs_natCast]; omega
  exact ⟨T,τ,ht.trans (B.soft_mono hl),hr,by rw [hq,hm]; rfl⟩

theorem program_soft :
    ∃ B : Budget, ∀ x : Fraction, ∃ T : ℕ, (T:ℝ) ≤ B.soft x.bits ∧
      Cmd.Runs program x.store T (quotientStore x) := by
  obtain ⟨t,cost,runs⟩ := Cmd.affordable_iff.mp program_affordable
  obtain ⟨B,h⟩ := cost.to_soft (by intro x; simp only [Fraction.bits,length_intBits]; omega)
  exact ⟨B,fun x => ⟨t x,h x,runs x⟩⟩

theorem program_spec :
    ∃ B : Budget, ∀ x : Fraction, ∃ (T : ℕ) (q r : ℤ),
      (T:ℝ) ≤ B.soft x.bits ∧ Cmd.Runs program x.store T (pairStore (intBits q) (intBits r)) ∧
      x.num = x.den*q+r ∧ 0 ≤ r ∧ r < x.den ∧
      (intBits q).length ≤ (intBits x.num).length ∧
      (intBits r).length ≤ (intBits x.den).length := by
  obtain ⟨B,h⟩ := program_soft
  refine ⟨B,fun x => ?_⟩
  obtain ⟨T,ht,hr⟩ := h x
  have hp : 0 < (x.den:ℤ) := by exact_mod_cast x.positive
  obtain ⟨he,hl,hu⟩ := divRem_spec x.num x.den hp
  have hw := signedNewton_size x.num x.den x.positive
  rw [signedNewton_correct _ _ x.positive] at hw
  refine ⟨T,(divRem x.num x.den).1,(divRem x.num x.den).2,ht,hr,he,hl,hu,?_⟩
  simp only [length_intBits,Int.natAbs_natCast]
  omega

namespace Fraction

def roundProgram (up : Bool) := roundClean fastMultiply up
def combineProgram (minus : Bool) := collect (ordered (combineCmd fastMultiply minus)) 7 6
def mulProgram := collect (ordered (mulCmd fastMultiply)) 4 5
def divideProgram := collect (ordered (divideCmd fastMultiply)) 4 5
def gridProgram (up : Bool) := gridCmd fastMultiply up

theorem roundProgram_affordable (up : Bool) :
    Cmd.Affordable (roundProgram up) bits (fun _ => 1) store
      (fun x => wordResult (intBits (if up then ceilDiv x.num x.den else floorDiv x.num x.den))) :=
  round_affordable fastMultiply up

theorem combineProgram_affordable (minus : Bool) :
    Cmd.Affordable (combineProgram minus) pairLength (fun _ => 1) pairInput
      (fun p => (if minus then p.1.sub p.2 else p.1.add p.2).store) :=
  combine_affordable fastMultiply minus

theorem mulProgram_affordable :
    Cmd.Affordable mulProgram pairLength (fun _ => 1) pairInput
      (fun p => (p.1.mul p.2).store) :=
  mul_affordable fastMultiply

theorem divideProgram_affordable :
    Cmd.Affordable divideProgram (fun z : DivArgs => pairLength z.val)
      (fun _ => 1) (fun z => pairInput z.val)
      (fun z => (z.val.1.divide z.val.2 z.property).store) :=
  divide_affordable fastMultiply

theorem gridProgram_soft :
    ∃ B : Budget, ∀ (up : Bool) (x : Fraction) (k : ℕ) (σ : Cmd.Store),
      σ 0 = intBits x.num → σ 1 = intBits x.den → (σ 2).length = k →
      (∀ r, 3 ≤ r → σ r = []) →
      ∃ (T : ℕ) (τ : Cmd.Store), (T:ℝ) ≤ B.soft (gridLength x k) ∧
        Cmd.Runs (gridProgram up) σ T τ ∧
        τ 24 = intBits (if up then (x.upper k).num else (x.lower k).num) ∧
        τ 3 = intBits ((2:ℤ)^k) :=
  grid_soft fastMultiply

end Fraction
end EntropyFiber.Division
