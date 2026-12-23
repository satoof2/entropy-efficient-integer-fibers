module

public import Mathlib.Tactic
public import EntropyFiber.Machine
public import CslibFrontier.Foundations.Algebra.DFT

@[expose] public section
namespace EntropyFiber.Multiply

/-- Little-endian binary input; leading zeroes are allowed. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

/-- Reference shift-and-add evaluator. This has no bit-machine cost claim. -/
def product : List Bool → List Bool → ℕ
  | [], _ => 0
  | b :: bs, ys => (if b then value ys else 0) + 2 * product bs ys

theorem product_correct (xs ys : List Bool) :
    product xs ys = value xs * value ys := by
  induction xs with
  | nil => simp [product, value]
  | cons b bs ih => cases b <;> simp [product, value, ih] <;> ring

/-- Sign application also accepts negative-zero input. -/
def signedValue (negative : Bool) (xs : List Bool) : ℤ :=
  if negative then -(value xs : ℤ) else (value xs : ℤ)

def signedProduct (sx sy : Bool) (xs ys : List Bool) : ℤ :=
  if sx != sy then -(product xs ys : ℤ) else (product xs ys : ℤ)

theorem signedProduct_correct (sx sy : Bool) (xs ys : List Bool) :
    signedProduct sx sy xs ys = signedValue sx xs * signedValue sy ys := by
  cases sx <;> cases sy <;>
    simp [signedProduct, signedValue, product_correct, Nat.cast_mul]

/-- Carry propagation through a binary word. -/
def increment : List Bool → List Bool
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: increment xs

theorem increment_correct (xs : List Bool) : value (increment xs) = value xs + 1 := by
  induction xs with
  | nil => simp [increment, value]
  | cons b xs ih => cases b <;> simp [increment, value, ih] <;> omega

/-- Ripple-carry addition, operating only on bits. -/
def add (xs ys : List Bool) (carry : Bool := false) : List Bool :=
  match xs, ys with
  | [], ys => if carry then increment ys else ys
  | xs, [] => if carry then increment xs else xs
  | x :: xs, y :: ys =>
      (xor (xor x y) carry) :: add xs ys ((x && y) || (carry && (x || y)))

theorem add_correct (xs ys : List Bool) (carry : Bool) :
    value (add xs ys carry) = value xs + value ys + (if carry then 1 else 0) := by
  induction xs generalizing ys carry with
  | nil => cases carry <;> simp [add, value, increment_correct]
  | cons x xs ih =>
    cases ys with
    | nil => cases carry <;> simp [add, value, increment_correct]
    | cons y ys =>
      cases x <;> cases y <;> cases carry <;>
        simp [add, value, ih] <;> omega

/-- Schoolbook binary product, with an explicit binary output. -/
def multiply : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: bs, ys =>
      let shifted := false :: multiply bs ys
      if b then add ys shifted else shifted

theorem multiply_correct (xs ys : List Bool) :
    value (multiply xs ys) = value xs * value ys := by
  induction xs with
  | nil => simp [multiply, value]
  | cons b bs ih =>
    cases b <;> simp [multiply, add_correct, value, ih] <;> ring

theorem increment_length (xs : List Bool) : (increment xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [increment]
  | cons b xs ih => cases b <;> simp [increment]; omega

theorem add_length (xs ys : List Bool) (carry : Bool) :
    (add xs ys carry).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing ys carry with
  | nil => cases carry <;> simp [add, increment_length]
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases carry with
      | false => simp [add]
      | true => simpa [add] using increment_length (x :: xs)
    | cons y ys =>
      simp only [add, List.length_cons]
      have := ih ys ((x && y) || (carry && (x || y)))
      omega

/-- One low zero bit is a left shift; this is a single actual machine instruction. -/
theorem shift_runs (r : ℕ) (σ : Cmd.Store) :
    Cmd.Runs (Cmd.push r false) σ 1 (Function.update σ r (false :: σ r)) :=
  Cmd.Runs.push

theorem shift_correct (xs : List Bool) : value (false :: xs) = 2 * value xs := by
  simp [value]

theorem shift_preserves (r s : ℕ) (h : s ≠ r) (σ : Cmd.Store) :
    Function.update σ r (false :: σ r) s = σ s := by
  simp [Function.update, h]

/-- Compatibility with the decoder used by ticket 05. -/
theorem value_eq_machine (xs : List Bool) : value xs = EntropyFiber.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change value xs = List.foldr Nat.bit 0 xs at ih
    cases b <;> simp [value, EntropyFiber.value, Nat.bit, ih]; omega

theorem multiply_length (xs ys : List Bool) :
    (multiply xs ys).length ≤ 2 * xs.length + ys.length := by
  induction xs with
  | nil => simp [multiply]
  | cons b xs ih =>
    cases b with
    | false => simp only [multiply, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    | true =>
      have h := add_length ys (false :: multiply xs ys) false
      simp only [multiply, ↓reduceIte]
      simp only [List.length_cons] at h ⊢
      omega

def signedMultiply (sx sy : Bool) (xs ys : List Bool) : Bool × List Bool :=
  (sx != sy, multiply xs ys)

theorem signedMultiply_correct (sx sy : Bool) (xs ys : List Bool) :
    signedValue (signedMultiply sx sy xs ys).1 (signedMultiply sx sy xs ys).2 =
      signedValue sx xs * signedValue sy ys := by
  cases sx <;> cases sy <;>
    simp [signedMultiply, signedValue, multiply_correct, Nat.cast_mul]

/-- A finite two-way branch; an empty register follows the zero case. -/
def bitBranch (r : ℕ) (f : Bool → Cmd) : Cmd :=
  Cmd.branch r (f false) (f false) (f true)

theorem bitBranch_runs (r : ℕ) (f : Bool → Cmd) (σ τ : Cmd.Store)
    (b : Bool) (bs : List Bool) (h : σ r = b :: bs) (T : ℕ)
    (run : Cmd.Runs (f b) σ T τ) : Cmd.Runs (bitBranch r f) σ (T + 1) τ := by
  apply Cmd.Runs.branch
  cases b <;> simpa [Cmd.select, h] using run

/-- Full-adder cell. Inputs are inspected, outputs are pushed to separate stacks. -/
def fullAdder (x y c out next : ℕ) : Cmd :=
  bitBranch x fun a => bitBranch y fun b => bitBranch c fun carry =>
    Cmd.seq (Cmd.push out (xor (xor a b) carry))
      (Cmd.push next ((a && b) || (carry && (a || b))))

/-- Five real machine steps: three inspections and two writes. -/
theorem fullAdder_runs (x y c out next : ℕ) (σ : Cmd.Store)
    (a b carry : Bool) (xs ys cs : List Bool)
    (hx : σ x = a :: xs) (hy : σ y = b :: ys) (hc : σ c = carry :: cs) :
    Cmd.Runs (fullAdder x y c out next) σ 5
      (Function.update
        (Function.update σ out (xor (xor a b) carry :: σ out)) next
        (((a && b) || (carry && (a || b))) ::
          (Function.update σ out (xor (xor a b) carry :: σ out)) next)) := by
  unfold fullAdder
  exact bitBranch_runs _ _ _ _ _ _ hx 4
    (bitBranch_runs _ _ _ _ _ _ hy 3
      (bitBranch_runs _ _ _ _ _ _ hc 2 (Cmd.Runs.seq Cmd.Runs.push Cmd.Runs.push)))

theorem fullAdder_value (a b c : Bool) :
    (if xor (xor a b) c then 1 else 0) +
      2 * (if (a && b) || (c && (a || b)) then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem fullAdder_preserves (σ : Cmd.Store) (out next r : ℕ)
    (s k : Bool) (ho : r ≠ out) (hn : r ≠ next) :
    Function.update (Function.update σ out (s :: σ out)) next
      (k :: (Function.update σ out (s :: σ out)) next) r = σ r := by
  simp [Function.update_of_ne, ho, hn]

/-- Local layout: input 0, reversed zero prefix 1, carry flag 2. -/
def incStore (σ : Cmd.Store) (xs zs flag : List Bool) : Cmd.Store :=
  fun r => if r = 0 then xs else if r = 1 then zs else if r = 2 then flag else σ r

@[simp] theorem incStore_zero (σ : Cmd.Store) (xs zs flag : List Bool) :
    incStore σ xs zs flag 0 = xs := rfl
@[simp] theorem incStore_one (σ : Cmd.Store) (xs zs flag : List Bool) :
    incStore σ xs zs flag 1 = zs := rfl
@[simp] theorem incStore_two (σ : Cmd.Store) (xs zs flag : List Bool) :
    incStore σ xs zs flag 2 = flag := rfl

@[simp] theorem incStore_update_zero (σ : Cmd.Store) (xs zs flag w : List Bool) :
    Function.update (incStore σ xs zs flag) 0 w = incStore σ w zs flag := by
  funext r; by_cases h : r = 0 <;> simp [incStore, Function.update, h]
@[simp] theorem incStore_update_one (σ : Cmd.Store) (xs zs flag w : List Bool) :
    Function.update (incStore σ xs zs flag) 1 w = incStore σ xs w flag := by
  funext r; by_cases h : r = 0 <;> by_cases h' : r = 1 <;>
    simp_all [incStore, Function.update]
@[simp] theorem incStore_update_two (σ : Cmd.Store) (xs zs flag w : List Bool) :
    Function.update (incStore σ xs zs flag) 2 w = incStore σ xs zs w := by
  funext r; by_cases h : r = 0 <;> by_cases h' : r = 1 <;> by_cases h'' : r = 2 <;>
    simp_all [incStore, Function.update]

open Cmd in
def carryBody : Cmd :=
  branch 0 (push 0 true ;; pop 2)
    (pop 0 ;; push 0 true ;; pop 2) (pop 0 ;; push 1 false)

def carryLoop : Cmd := Cmd.loop 2 carryBody

/-- Specification of the state when the carry is exhausted. -/
def carryResult : List Bool → List Bool → List Bool × List Bool
  | [], zs => ([true], zs)
  | false :: xs, zs => (true :: xs, zs)
  | true :: xs, zs => carryResult xs (false :: zs)

theorem carryLoop_runs (σ : Cmd.Store) (xs zs : List Bool) :
    Cmd.Runs carryLoop (incStore σ xs zs [true]) (4 * xs.length + 6)
      (incStore σ (carryResult xs zs).1 (carryResult xs zs).2 []) := by
  induction xs generalizing zs with
  | nil =>
    have body : Cmd.Runs carryBody (incStore σ [] zs [true]) 3
        (incStore σ [true] zs []) := by
      apply Cmd.Runs.branch (T := 2)
      simpa [Cmd.select] using
        (Cmd.Runs.push (σ := incStore σ [] zs [true]) (r := 0) (a := true)).seq
          (Cmd.Runs.pop (r := 2))
    have done := Cmd.Runs.done (c := carryBody) (by simp : incStore σ [true] zs [] 2 = [])
    exact (Cmd.Runs.again (by simp) body done).mono (by simp)
  | cons b xs ih =>
    cases b with
    | false =>
      have body : Cmd.Runs carryBody (incStore σ (false :: xs) zs [true]) 4
          (incStore σ (true :: xs) zs []) := by
        apply Cmd.Runs.branch (T := 3)
        simpa [Cmd.select] using
          (Cmd.Runs.pop (σ := incStore σ (false :: xs) zs [true]) (r := 0)).seq
            ((Cmd.Runs.push (r := 0) (a := true)).seq (Cmd.Runs.pop (r := 2)))
      have done := Cmd.Runs.done (c := carryBody)
        (by simp : incStore σ (true :: xs) zs [] 2 = [])
      exact (Cmd.Runs.again (by simp) body done).mono (by simp)
    | true =>
      have body : Cmd.Runs carryBody (incStore σ (true :: xs) zs [true]) 3
          (incStore σ xs (false :: zs) [true]) := by
        apply Cmd.Runs.branch (T := 2)
        simpa [Cmd.select] using
          (Cmd.Runs.pop (σ := incStore σ (true :: xs) zs [true]) (r := 0)).seq
            (Cmd.Runs.push (r := 1) (a := false))
      exact (Cmd.Runs.again (by simp) body (ih (false :: zs))).mono (by simp; omega)

theorem carryResult_correct (xs zs : List Bool) :
    (carryResult xs zs).2.reverse ++ (carryResult xs zs).1 = zs.reverse ++ increment xs := by
  induction xs generalizing zs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => rfl
    | true => simpa [carryResult, increment, List.reverse_cons, List.append_assoc] using (ih (false :: zs))

theorem carryResult_length (xs zs : List Bool) :
    (carryResult xs zs).2.length ≤ xs.length + zs.length := by
  induction xs generalizing zs with
  | nil => simp [carryResult]
  | cons b xs ih =>
    cases b with
    | false => simp [carryResult]
    | true => simpa [carryResult, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (ih (false :: zs))

open Cmd in
def incrementMachine : Cmd := push 2 true ;; carryLoop ;; drain 1 0

/-- A fixed program, uniform in the word length, including restoration of the low bits. -/
theorem incrementMachine_runs (σ : Cmd.Store) (xs : List Bool) :
    Cmd.Runs incrementMachine (incStore σ xs [] []) (8 * xs.length + 8)
      (incStore σ (increment xs) [] []) := by
  have init : Cmd.Runs (Cmd.push 2 true) (incStore σ xs [] []) 1
      (incStore σ xs [] [true]) := by
    simpa using (Cmd.Runs.push (σ := incStore σ xs [] []) (r := 2) (a := true))
  have drain := Cmd.drain_runs (a := 1) (b := 0) (by decide)
    (incStore σ (carryResult xs []).1 (carryResult xs []).2 [])
  simp only [incStore_one, incStore_zero, incStore_update_one, incStore_update_zero] at drain
  have result := carryResult_correct xs []
  simp only [List.reverse_nil, List.nil_append] at result
  rw [result] at drain
  have bound := carryResult_length xs []
  simp only [List.length_nil, Nat.add_zero] at bound
  exact (init.seq ((carryLoop_runs σ xs []).seq drain)).mono (by omega)

theorem incrementMachine_preserves (σ : Cmd.Store) (xs : List Bool) (r : ℕ)
    (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r ≠ 2) :
    incStore σ (increment xs) [] [] r = σ r := by simp [incStore, h0, h1, h2]

theorem incrementMachine_affordable (σ : Cmd.Store) :
    Cmd.Affordable incrementMachine List.length (fun _ => 1)
      (fun xs => incStore σ xs [] []) (fun xs => incStore σ (increment xs) [] []) := by
  refine ⟨0, Budget.unit.scale 8 (by norm_num), fun xs =>
    ⟨8 * xs.length + 8, ?_, incrementMachine_runs σ xs⟩⟩
  simp [Budget.soft_scale, Budget.soft_unit, Nat.cast_add, Nat.cast_mul]
  ring_nf
  exact le_rfl

/-- Evaluation of uncarried coefficients at radix two. -/
def coefficientValue : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 2 * coefficientValue as

def coefficientAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: coefficientAdd xs ys

theorem coefficientAdd_value (xs ys : List ℕ) :
    coefficientValue (coefficientAdd xs ys) = coefficientValue xs + coefficientValue ys := by
  induction xs generalizing ys with
  | nil => simp [coefficientAdd, coefficientValue]
  | cons x xs ih =>
    cases ys <;> simp [coefficientAdd, coefficientValue, ih]; omega

def convolution : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => coefficientAdd (bs.map (a * ·)) (0 :: convolution as bs)

theorem coefficientValue_scale (a : ℕ) (xs : List ℕ) :
    coefficientValue (xs.map (a * ·)) = a * coefficientValue xs := by
  induction xs with
  | nil => simp [coefficientValue]
  | cons x xs ih => simp [coefficientValue, ih]; ring

theorem convolution_value (xs ys : List ℕ) :
    coefficientValue (convolution xs ys) = coefficientValue xs * coefficientValue ys := by
  induction xs with
  | nil => simp [convolution, coefficientValue]
  | cons x xs ih =>
    simp [convolution, coefficientAdd_value, coefficientValue_scale, coefficientValue, ih]
    ring

def digits (xs : List Bool) : List ℕ := xs.map (fun b => if b then 1 else 0)

theorem digits_value (xs : List Bool) : coefficientValue (digits xs) = value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (if b then 1 else 0) + 2 * coefficientValue (digits xs) =
      (if b then 1 else 0) + 2 * value xs
    rw [ih]

/-- Propagate a natural carry one column at a time. Remaining carry is encoded at the end. -/
def carryDigits : List ℕ → ℕ → List Bool
  | [], c => c.bits
  | a :: as, c => decide ((a + c) % 2 = 1) :: carryDigits as ((a + c) / 2)

theorem carryDigits_value (xs : List ℕ) (c : ℕ) :
    value (carryDigits xs c) = coefficientValue xs + c := by
  induction xs generalizing c with
  | nil => simpa [carryDigits, coefficientValue, value_eq_machine] using EntropyFiber.value_bits c
  | cons a xs ih =>
    simp only [carryDigits, value, ih, coefficientValue]
    have h := Nat.mod_lt (a + c) (by decide : 0 < 2)
    have e := Nat.mod_add_div (a + c) 2
    by_cases h' : (a + c) % 2 = 1 <;> simp [h'] <;> omega

def convolutionMultiply (xs ys : List Bool) : List Bool :=
  carryDigits (convolution (digits xs) (digits ys)) 0

theorem convolutionMultiply_correct (xs ys : List Bool) :
    value (convolutionMultiply xs ys) = value xs * value ys := by
  simp [convolutionMultiply, carryDigits_value, convolution_value, digits_value]

theorem coefficientAdd_length (xs ys : List ℕ) :
    (coefficientAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [coefficientAdd]
  | cons x xs ih => cases ys <;> simp [coefficientAdd, ih, Nat.succ_max_succ]

theorem convolution_length (xs ys : List ℕ) :
    (convolution xs ys).length ≤ xs.length + ys.length := by
  induction xs with
  | nil => simp [convolution]
  | cons x xs ih =>
    simp only [convolution, coefficientAdd_length, List.length_map, List.length_cons]
    omega

theorem coefficientAdd_bound (xs ys : List ℕ) (A B : ℕ)
    (hx : ∀ a ∈ xs, a ≤ A) (hy : ∀ b ∈ ys, b ≤ B) :
    ∀ z ∈ coefficientAdd xs ys, z ≤ A + B := by
  induction xs generalizing ys with
  | nil => intro z hz; exact (hy z hz).trans (by omega)
  | cons x xs ih =>
    cases ys with
    | nil => intro z hz; exact (hx z hz).trans (by omega)
    | cons y ys =>
      intro z hz
      simp only [coefficientAdd, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have := hx x (by simp); have := hy y (by simp); omega
      · exact ih ys (fun a ha => hx a (by simp [ha]))
          (fun b hb => hy b (by simp [hb])) z hz

theorem convolution_bound (xs ys : List ℕ) (B : ℕ) (hy : ∀ b ∈ ys, b ≤ B) :
    ∀ z ∈ convolution xs ys, z ≤ xs.sum * B := by
  induction xs with
  | nil => simp [convolution]
  | cons x xs ih =>
    intro z hz
    have h := coefficientAdd_bound (ys.map (x * ·)) (0 :: convolution xs ys)
      (x * B) (xs.sum * B)
      (by intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact Nat.mul_le_mul_left x (hy b hb))
      (by intro a ha; rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · exact ih a ha) z hz
    simpa [List.sum_cons, Nat.add_mul] using h

theorem digits_sum_le (xs : List Bool) : (digits xs).sum ≤ xs.length := by
  induction xs with
  | nil => simp [digits]
  | cons b xs ih => cases b <;> simp_all [digits] <;> omega

theorem binary_convolution_bound (xs ys : List Bool) :
    ∀ z ∈ convolution (digits xs) (digits ys), z ≤ xs.length := by
  intro z hz
  have h := convolution_bound (digits xs) (digits ys) 1
    (by intro b hb; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; cases a <;> decide) z hz
  simpa using h.trans (by simpa using digits_sum_le xs)

/-- Carries never exceed a common bound on the columns and the incoming carry. -/
theorem carry_step_bound (a c B : ℕ) (ha : a ≤ B) (hc : c ≤ B) :
    (a + c) / 2 ≤ B := by omega

theorem carryDigits_length (xs : List ℕ) (c B : ℕ)
    (hx : ∀ a ∈ xs, a ≤ B) (hc : c ≤ B) :
    (carryDigits xs c).length ≤ xs.length + B.size := by
  induction xs generalizing c with
  | nil => simpa [carryDigits, ← Nat.size_eq_bits_len] using Nat.size_le_size hc
  | cons a xs ih =>
    have h := ih ((a + c) / 2) (fun z hz => hx z (by simp [hz]))
      (carry_step_bound a c B (hx a (by simp)) hc)
    simp only [carryDigits, List.length_cons]
    omega

theorem convolutionMultiply_length (xs ys : List Bool) :
    (convolutionMultiply xs ys).length ≤ xs.length + ys.length + xs.length.size := by
  have h := carryDigits_length (convolution (digits xs) (digits ys)) 0 xs.length
    (binary_convolution_bound xs ys) (Nat.zero_le _)
  have h' := convolution_length (digits xs) (digits ys)
  simp only [digits, List.length_map] at h h' ⊢
  exact h.trans (by omega)

section Transform
open Cslib
variable {R : Type*} [CommRing R]

/-- Each split needs a half-turn at the current root. -/
def turns : ℕ → R → Prop
  | 0, _ => True
  | k+1, w => w ^ (2^k : ℕ) = -1 ∧ turns k (w^2)

def radix : (k : ℕ) → R → (Fin (2^k) → R) → Fin (2^k) → R
  | 0, _, a => a
  | k+1, w, a =>
    have hn : 2^(k+1) = 2 * 2^k := by rw [pow_succ, Nat.mul_comm]
    let e := radix k (w^2) (fun i => a ⟨2*i.val, by omega⟩)
    let o := radix k (w^2) (fun i => a ⟨2*i.val+1, by omega⟩)
    fun j => if h : j.val < 2^k then
      e ⟨j.val,h⟩ + w^j.val * o ⟨j.val,h⟩
    else
      e ⟨j.val-2^k, by omega⟩ - w^(j.val-2^k) * o ⟨j.val-2^k, by omega⟩

theorem radix_eq (k : ℕ) (w : R) (h : turns k w) (a : Fin (2^k) → R) :
    radix k w a = dft w a := by
  induction k generalizing w with
  | zero => exact (dft_fin_one w a).symm
  | succ k ih =>
    rw [turns] at h
    have hn : 2^(k+1) = 2 * 2^k := by rw [pow_succ, Nat.mul_comm]
    funext j
    simp only [radix, ih _ h.2]
    split
    · next hj => exact (dft_eq_add_of_lt hn w a j hj).symm
    · next hj => exact (dft_eq_sub_of_le hn h.1 a j (le_of_not_gt hj)).symm

def spectralProduct (k : ℕ) (w inv : R) (a b : Fin (2^k) → R) : Fin (2^k) → R :=
  let x := radix k w a
  let y := radix k w b
  let z := radix k w (fun j => x j * y j)
  fun i => inv * z (-i)

theorem spectralProduct_coeff (k : ℕ) (w inv : R) (h : turns k w)
    (hp : IsPrincipalRoot w (2^k)) (hw : w ^ (2^k : ℕ) = 1)
    (hi : inv * ((2^k : ℕ) : R) = 1) (p q : Polynomial R)
    (hd : p.natDegree + q.natDegree < 2^k) (i : Fin (2^k)) :
    spectralProduct k w inv (fun j => p.coeff j) (fun j => q.coeff j) i =
      (p*q).coeff i := by
  have conv (a b : Fin (2^k) → R) :
      (fun j => dft w a j * dft w b j) = dft w (cyclicConv a b) :=
    funext fun j => (dft_cyclicConv hw a b j).symm
  simp only [spectralProduct, radix_eq k w h, conv, dft_dft_neg hp,
    ← mul_assoc, hi, one_mul, cyclicConv_coeff hd]


theorem turns_of_half (k : ℕ) (w : R) (h : w ^ (2^k : ℕ) = -1) :
    turns (k+1) w := by
  induction k generalizing w with
  | zero => exact ⟨h, trivial⟩
  | succ k ih =>
    refine ⟨h, ih (w^2) ?_⟩
    rw [← pow_mul, Nat.mul_comm, ← pow_succ]
    exact h

abbrev FermatRing (k : ℕ) := ZMod (2^(2^k) + 1)

theorem fermat_half (k : ℕ) : (2 : FermatRing k) ^ (2^k : ℕ) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h : ∀ m : ℕ, ((2^m + 1 : ℕ) : FermatRing k) = (2 : FermatRing k)^m + 1 := by
    intro m
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← h]
  exact ZMod.natCast_self _

def fermatInv (k : ℕ) : FermatRing k := -(2^(2^k - (k+1) : ℕ))

theorem fermatInv_spec (k : ℕ) :
    fermatInv k * ((2^(k+1) : ℕ) : FermatRing k) = 1 := by
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  rw [fermatInv, Nat.cast_pow, Nat.cast_ofNat, neg_mul, ← pow_add,
    Nat.sub_add_cancel hk, fermat_half, neg_neg]

theorem fermat_coeff (k : ℕ) (p q : Polynomial (FermatRing k))
    (hd : p.natDegree + q.natDegree < 2^(k+1)) (i : Fin (2^(k+1))) :
    spectralProduct (k+1) 2 (fermatInv k) (fun j => p.coeff j) (fun j => q.coeff j) i =
      (p*q).coeff i := by
  have hp := IsPrincipalRoot.of_pow_two_pow_eq_neg_one (fermat_half k)
  exact spectralProduct_coeff _ _ _ (turns_of_half k _ (fermat_half k)) hp
    hp.pow_eq_one (fermatInv_spec k) p q hd i

theorem fermat_recover (k : ℕ) (p q : Polynomial ℕ)
    (hd : p.natDegree + q.natDegree < 2^(k+1)) (i : Fin (2^(k+1)))
    (hb : (p*q).coeff i < 2^(2^k) + 1) :
    (spectralProduct (k+1) 2 (fermatInv k) (fun j => ↑(p.coeff j))
      (fun j => ↑(q.coeff j)) i).val = (p*q).coeff i := by
  let f := Nat.castRingHom (FermatRing k)
  have h := fermat_coeff k (p.map f) (q.map f)
    (lt_of_le_of_lt (Nat.add_le_add Polynomial.natDegree_map_le
      Polynomial.natDegree_map_le) hd) i
  rw [← Polynomial.map_mul] at h
  simp only [Polynomial.coeff_map, f, Nat.coe_castRingHom] at h
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hb]

end Transform

open Polynomial

noncomputable def blocks (b : ℕ) : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 0
  | n+1, x => C (x % b) + X * blocks b n (x / b)

theorem blocks_degree (b n x : ℕ) : (blocks b n x).natDegree ≤ n := by
  induction n generalizing x with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      have := ih (x / b)
      omega

theorem blocks_eval (b n x : ℕ) (hx : x < b^n) : (blocks b n x).eval b = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [blocks, hx]
  | succ n ih =>
    have h : x / b < b^n := (Nat.div_lt_iff_lt_mul (by
      by_contra! e
      simp [Nat.eq_zero_of_le_zero e] at hx)).mpr (by rwa [← pow_succ])
    simp [blocks, ih _ h, Nat.mod_add_div]

theorem blocks_mass (b n x : ℕ) (hb : 0 < b) : (blocks b n x).eval 1 ≤ n*b := by
  induction n generalizing x with
  | zero => simp [blocks]
  | succ n ih =>
    simp [blocks, Nat.succ_mul]
    have := ih (x/b)
    have := Nat.mod_lt x hb
    omega

def blockDigit (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, x, 0 => x % b
  | n+1, x, i+1 => blockDigit b n (x/b) i

theorem blockDigit_eq (b n x i : ℕ) :
    blockDigit b n x i = (blocks b n x).coeff i := by
  induction n generalizing x i with
  | zero => simp [blockDigit, blocks]
  | succ n ih => cases i <;> simp [blockDigit, blocks, coeff_X_mul, ih]

def blockProduct (t x y : ℕ) : ℕ :=
  let b := 2^(2^t : ℕ)
  let z := spectralProduct (t+2+1) 2 (fermatInv (t+2))
    (fun j => ↑(blockDigit b (2^t) x j)) (fun j => ↑(blockDigit b (2^t) y j))
  ∑ i : Fin (2^(t+2+1)), (z i).val * b^i.val


theorem blockProduct_correct (t x y : ℕ)
    (hx : x < (2^(2^t : ℕ))^(2^t : ℕ)) (hy : y < (2^(2^t : ℕ))^(2^t : ℕ)) :
    blockProduct t x y = x*y := by
  let b : ℕ := 2^(2^t : ℕ)
  let p := blocks b (2^t) x
  let q := blocks b (2^t) y
  have hd : p.natDegree + q.natDegree < 2^(t+2+1) := by
    have h := Nat.add_le_add (blocks_degree b (2^t) x) (blocks_degree b (2^t) y)
    change p.natDegree + q.natDegree ≤ 2^t + 2^t at h
    have : 0 < 2^t := by positivity
    rw [pow_succ, pow_add]
    omega
  have hd' := lt_of_le_of_lt (natDegree_mul_le (p := p) (q := q)) hd
  have hm : (p*q).eval 1 ≤ 2^(2^(t+2) : ℕ) := by
    rw [eval_mul]
    have hb : 0 < b := by unfold b; positivity
    apply (Nat.mul_le_mul (blocks_mass b (2^t) x hb) (blocks_mass b (2^t) y hb)).trans
    unfold b
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have : t < 2^t := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have bound (i : Fin (2^(t+2+1))) : (p*q).coeff i < 2^(2^(t+2) : ℕ) + 1 := by
    rw [eval_eq_sum_range' hd'] at hm
    simp only [one_pow, mul_one] at hm
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := (p*q).coeff)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr i.isLt)).trans hm)
  have he : (p*q).eval b = x*y := by
    rw [eval_mul, blocks_eval _ _ _ hx, blocks_eval _ _ _ hy]
  rw [← he, eval_eq_sum_range' hd', ← Fin.sum_univ_eq_sum_range]
  unfold blockProduct
  simp only [blockDigit_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z => z * b^i.val) (fermat_recover _ p q hd i (bound i))


def blockLevel (n : ℕ) := (n.size + 1) / 2

theorem blockLevel_fits (x n : ℕ) (h : x.size ≤ n) :
    x < (2^(2^blockLevel n : ℕ))^(2^blockLevel n : ℕ) := by
  rw [← pow_mul, ← pow_add, ← Nat.size_le]
  apply h.trans
  apply (Nat.size_le.mp (le_refl n.size)).le.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold blockLevel
  omega

theorem blockLevel_capacity (n : ℕ) : 2^blockLevel n * 2^blockLevel n ≤ 4 * (n+1) := by
  rw [← pow_add]
  cases h : n.size with
  | zero => simp [blockLevel, h]; omega
  | succ m =>
    have hl : 2^m ≤ n := le_of_not_gt (fun e => by have := Nat.size_le.mpr e; omega)
    have he : blockLevel n + blockLevel n ≤ m + 2 := by unfold blockLevel; omega
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
    rw [pow_add]
    omega

def transformMul (x y : ℕ) := blockProduct (blockLevel (max x.size y.size)) x y

theorem transformMul_correct (x y : ℕ) : transformMul x y = x*y :=
  blockProduct_correct _ _ _ (blockLevel_fits x _ (le_max_left _ _))
    (blockLevel_fits y _ (le_max_right _ _))

def transformSigned (x y : ℤ) : List Bool :=
  let z := transformMul x.natAbs y.natAbs
  (decide (z ≠ 0) && (decide (x < 0) != decide (y < 0))) :: natBits z

theorem transformSigned_correct (x y : ℤ) : transformSigned x y = intBits (x*y) := by
  simp only [transformSigned, transformMul_correct, intBits, Int.natAbs_mul]
  congr 1
  simp [mul_neg_iff]
  grind


def transformWords : List Bool → List Bool → List Bool
  | sx :: xs, sy :: ys =>
    let z := transformMul (value xs) (value ys)
    (decide (z ≠ 0) && (sx != sy)) :: natBits z
  | _, _ => [false, false]

theorem transformWords_correct (x y : ℤ) :
    transformWords (intBits x) (intBits y) = intBits (x*y) := by
  rw [← transformSigned_correct]
  simp [transformWords, intBits, value_eq_machine, transformSigned]

theorem transformWords_length (x y : ℤ) :
    (transformWords (intBits x) (intBits y)).length ≤
      (intBits x).length + (intBits y).length := by
  rw [transformWords_correct, length_intBits, length_intBits, length_intBits, Int.natAbs_mul]
  have h : (x.natAbs*y.natAbs).size ≤ x.natAbs.size + y.natAbs.size := by
    rw [Nat.size_le, pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.size_le.mp (le_refl x.natAbs.size)).le)
      (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp (le_refl y.natAbs.size)) (by positivity))
  omega


def slots (n : ℕ) := 8 * 2^blockLevel n
def childBits (n : ℕ) := 4 * 2^blockLevel n + 1

theorem slots_eq (n : ℕ) : slots n = 2^(blockLevel n+2+1) := by
  unfold slots
  rw [pow_succ, pow_add]
  ring

theorem residue_fits (n : ℕ) (z : FermatRing (blockLevel n+2)) :
    z.val.size ≤ childBits n := by
  rw [Nat.size_le]
  apply lt_of_lt_of_le z.val_lt
  unfold childBits
  rw [pow_add, show 2^blockLevel n * 2^2 = 4 * 2^blockLevel n by ring, pow_succ]
  have : 0 < 2^(4 * 2^blockLevel n : ℕ) := by positivity
  omega

theorem child_shrink (n : ℕ) (h : 16 ≤ n.size) :
    4 * (childBits n).size ≤ 3 * n.size := by
  have hs : (childBits n).size ≤ blockLevel n + 3 := by
    rw [Nat.size_le, childBits, pow_add]
    have : 0 < 2^blockLevel n := by positivity
    omega
  unfold blockLevel at hs
  omega

theorem child_lt (n : ℕ) (h : 16 ≤ n.size) : childBits n < n := by
  by_contra! e
  have := Nat.size_le_size e
  have := child_shrink n h
  omega

theorem batch_bits (n : ℕ) (h : 0 < n) : slots n * childBits n ≤ 320*n := by
  have cap := blockLevel_capacity n
  have hs : 1 ≤ 2^blockLevel n := Nat.one_le_pow _ _ (by decide)
  unfold slots childBits
  nlinarith [Nat.mul_le_mul_left (2^blockLevel n) hs]

theorem child_weight (n : ℕ) (h : 16 ≤ n.size) :
    640 * (childBits n).size^24 ≤ n.size^24 := by
  have he := Nat.pow_le_pow_left (child_shrink n h) 24
  rw [mul_pow, mul_pow] at he
  omega

/-- Count pointwise products once per slot. The second term budgets two logarithmic
factors for the local work. A machine implementation must justify that budget. -/
def treeCost (n : ℕ) : ℕ :=
  if h : 16 ≤ n.size then
    slots n * treeCost (childBits n) + n * n.size^2
  else n*n
termination_by n
decreasing_by exact child_lt n h

theorem treeCost_bound (n : ℕ) (hn : 0 < n) :
    treeCost n ≤ 65536 * n * n.size^24 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [treeCost]
    have hs := Nat.size_pos.mpr hn
    split
    · next h =>
      have recBound := ih _ (child_lt n h) (by unfold childBits; omega)
      have step : 2 * (slots n * treeCost (childBits n)) ≤ 65536 * n * n.size^24 := by
        calc
          _ ≤ 2 * (slots n * (65536 * childBits n * (childBits n).size^24)) := by gcongr
          _ = 2 * 65536 * (slots n * childBits n) * (childBits n).size^24 := by ring
          _ ≤ 2 * 65536 * (320*n) * (childBits n).size^24 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (batch_bits n hn))
          _ = 65536 * n * (640 * (childBits n).size^24) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (child_weight n h)
      have low := Nat.mul_le_mul_left n (Nat.pow_le_pow_right hs (by decide : 2 ≤ 24))
      rw [mul_assoc 65536] at step ⊢
      omega
    · next h =>
      have lim := Nat.size_le.mp (show n.size ≤ 16 by omega)
      have one : 1 ≤ n.size^24 := Nat.one_le_pow _ _ hs
      exact (show n*n ≤ 65536*n by exact Nat.mul_le_mul_right n lim.le).trans
        (Nat.le_mul_of_pos_right _ one)

theorem size_log_bound (n : ℕ) (hn : 0 < n) :
    (n.size : ℝ) ≤ (2 / Real.log 2) * Real.log (2+n) := by
  have hs := Nat.size_pos.mpr hn
  have h : 2^n.size ≤ n*2 := by
    have he := Nat.lt_size.mp (show n.size-1 < n.size by omega)
    calc
      _ = 2^(n.size-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hs]
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hh : (2:ℝ)^n.size ≤ (2+n)^2 := by
    have e : (2:ℝ)^n.size ≤ (n:ℝ)*2 := by exact_mod_cast h
    nlinarith
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Real.log_pow] at hl
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  norm_num at hl
  exact hl

noncomputable def treeBudget : Budget :=
  ⟨65536 * (2 / Real.log 2)^24, by positivity, 24⟩

theorem treeCost_soft (n : ℕ) (hn : 0 < n) :
    (treeCost n : ℝ) ≤ treeBudget.soft n := by
  calc
    _ ≤ 65536 * (n : ℝ) * (n.size : ℝ)^24 := by exact_mod_cast treeCost_bound n hn
    _ ≤ 65536 * (n : ℝ) * ((2 / Real.log 2) * Real.log (2+n))^24 := by
      gcongr
      exact size_log_bound n hn
    _ = _ := by unfold Budget.soft treeBudget; dsimp; rw [mul_pow]; ring

theorem recurrence_bound (T : ℕ → ℕ) (C : ℕ)
    (small : ∀ n, 0 < n → n.size < 16 → T n ≤ C * (n*n))
    (step : ∀ n, 16 ≤ n.size →
      T n ≤ slots n * T (childBits n) + C * (n * n.size^2))
    (n : ℕ) (hn : 0 < n) : T n ≤ C * treeCost n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [treeCost]
    split
    · next h =>
      have recBound := ih _ (child_lt n h) (by unfold childBits; omega)
      apply (step n h).trans
      rw [mul_add, mul_left_comm C (slots n)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ recBound) _
    · next h => exact small n hn (by omega)

abbrev Width (t : ℕ) : ℕ := 2^(t+2+1)

def cacheRows {α : Type*} {m : ℕ} (f : Fin m → α) : Fin m → α :=
  let rows := Vector.ofFn f
  fun i => rows[i.val]

theorem cacheRows_eq {α : Type*} {m : ℕ} (f : Fin m → α) : cacheRows f = f := by
  funext i
  simp [cacheRows]

section
variable {R : Type*} [CommRing R]

def cachedRadix : (k : ℕ) → R → (Fin (2^k) → R) → Fin (2^k) → R
  | 0, _, a => cacheRows a
  | k+1, w, a =>
    have hn : 2^(k+1) = 2 * 2^k := by rw [pow_succ, Nat.mul_comm]
    let e := cachedRadix k (w^2) (fun i => a ⟨2*i.val, by omega⟩)
    let o := cachedRadix k (w^2) (fun i => a ⟨2*i.val+1, by omega⟩)
    cacheRows fun j => if h : j.val < 2^k then
      e ⟨j.val,h⟩ + w^j.val * o ⟨j.val,h⟩
    else
      e ⟨j.val-2^k, by omega⟩ - w^(j.val-2^k) * o ⟨j.val-2^k, by omega⟩

theorem cachedRadix_eq (k : ℕ) (w : R) (a : Fin (2^k) → R) :
    cachedRadix k w a = radix k w a := by
  induction k generalizing w with
  | zero => exact cacheRows_eq a
  | succ k ih => simp only [cachedRadix, cacheRows_eq, ih, radix]

end

theorem value_split (w : ℕ) (xs : List Bool) :
    value xs = value (xs.take w) + 2^w * value (xs.drop w) := by
  induction w generalizing xs with
  | zero => simp [value]
  | succ w ih =>
    cases xs with
    | nil => simp [value]
    | cons b xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, value, pow_succ]
      rw [ih xs]
      ring

theorem split_digit (w : ℕ) (xs : List Bool) :
    value xs % 2^w = value (xs.take w) ∧ value xs / 2^w = value (xs.drop w) := by
  have h : value (xs.take w) < 2^w := by
    have he : (value (xs.take w)).size ≤ w := by
      rw [Nat.size_le]
      induction w generalizing xs with
      | zero => simp [value]
      | succ w ih =>
        cases xs with
        | nil => simp [value]
        | cons b xs =>
          have := ih xs
          simp only [List.take_succ_cons, value, pow_succ]
          split <;> omega
    exact Nat.size_le.mp he
  rw [value_split w xs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
  exact ⟨rfl,rfl⟩

def scanDigits (w : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | n+1, xs => value (xs.take w) :: scanDigits w n (xs.drop w)

theorem scanDigits_get (w n : ℕ) (xs : List Bool) (i : ℕ) :
    ((scanDigits w n xs)[i]?).getD 0 = blockDigit (2^w) n (value xs) i := by
  induction n generalizing xs i with
  | zero => simp [scanDigits, blockDigit]
  | succ n ih =>
    cases i <;> simp [scanDigits, blockDigit, (split_digit w xs).1, (split_digit w xs).2, ih]

def forward (t x : ℕ) : Fin (Width t) → FermatRing (t+2) :=
  let a := (scanDigits (2^t) (2^t) x.bits).toArray
  cachedRadix (t+2+1) 2 (fun j => ↑(a[j.val]?.getD 0))

theorem forward_eq (t x : ℕ) : forward t x =
    radix (t+2+1) (2 : FermatRing (t+2)) (fun j => ↑(blockDigit (2^(2^t : ℕ)) (2^t) x j)) := by
  have h : value x.bits = x := by rw [value_eq_machine, EntropyFiber.value_bits]
  simp [forward, cachedRadix_eq, scanDigits_get, h]

def rebuild (t : ℕ) (a : Fin (Width t) → FermatRing (t+2)) : ℕ :=
  let z := cachedRadix (t+2+1) 2 a
  ∑ i : Fin (Width t), (fermatInv (t+2) * z (-i)).val * (2^(2^t : ℕ))^i.val

/-- The second component counts leaf bit pairs, excluding transform work. -/
def productLayer (t x y : ℕ) (sub : ℕ → ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let a := forward t x
  let b := forward t y
  let table := Vector.ofFn (fun i : Fin (Width t) => sub (a i).val (b i).val)
  (rebuild t (fun i => ↑(table[i.val]).1), ∑ i : Fin (Width t), (table[i.val]).2)

theorem productLayer_spec (n x y c : ℕ) (sub : ℕ → ℕ → ℕ × ℕ)
    (hs : ∀ u v : ℕ, u.size ≤ childBits n → v.size ≤ childBits n →
      sub u v = (u*v,c)) :
    productLayer (blockLevel n) x y sub =
      (blockProduct (blockLevel n) x y, slots n * c) := by
  have e (a b : FermatRing (blockLevel n+2)) :
      sub a.val b.val = (a.val*b.val,c) :=
    hs _ _ (residue_fits n a) (residue_fits n b)
  simp only [productLayer, Vector.getElem_ofFn, Fin.eta, e, Nat.cast_mul, ZMod.natCast_zmod_val]
  apply Prod.ext
  · simp only [forward_eq, rebuild, cachedRadix_eq, blockProduct, spectralProduct]
  · simp [Width, slots_eq]

def recursiveProduct (n x y : ℕ) : ℕ × ℕ :=
  if _h : 16 ≤ n.size then
    productLayer (blockLevel n) x y (fun u v => recursiveProduct (childBits n) u v)
  else (value (multiply x.bits y.bits), n*n)
termination_by n
decreasing_by exact child_lt n _h

def leafPairs (n : ℕ) : ℕ :=
  if _h : 16 ≤ n.size then slots n * leafPairs (childBits n) else n*n
termination_by n
decreasing_by exact child_lt n _h

theorem recursiveProduct_spec (n x y : ℕ) (hx : x.size ≤ n) (hy : y.size ≤ n) :
    recursiveProduct n x y = (x*y,leafPairs n) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rw [recursiveProduct.eq_def, leafPairs.eq_def]
    split
    · next h =>
      rw [productLayer_spec n x y (leafPairs (childBits n)) _
        (fun u v => ih _ (child_lt n h) u v)]
      rw [blockProduct_correct _ _ _ (blockLevel_fits x n hx) (blockLevel_fits y n hy)]
    · rw [multiply_correct, value_eq_machine, value_eq_machine, EntropyFiber.value_bits, EntropyFiber.value_bits]

theorem recursiveProduct_leaf_soft (n x y : ℕ) (hn : 0 < n)
    (hx : x.size ≤ n) (hy : y.size ≤ n) :
    ((recursiveProduct n x y).2 : ℝ) ≤ treeBudget.soft n := by
  have h := recurrence_bound leafPairs 1
    (by intro m _ hm; rw [leafPairs.eq_def, dite_eq_right (by omega), one_mul])
    (by intro m hm; rw [leafPairs.eq_def, dite_eq_left hm]; omega) n hn
  rw [one_mul] at h
  rw [recursiveProduct_spec n x y hx hy]
  exact le_trans (Nat.cast_le.mpr h) (treeCost_soft n hn)
def recursiveWords : List Bool → List Bool → List Bool
  | sx :: xs, sy :: ys =>
    let z := (recursiveProduct (max xs.length ys.length) (value xs) (value ys)).1
    (decide (z ≠ 0) && (sx != sy)) :: natBits z
  | _, _ => [false,false]

theorem word_size (xs : List Bool) : (value xs).size ≤ xs.length := by
  rw [Nat.size_le]
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    rw [List.length_cons, pow_succ, value]
    split <;> omega

theorem recursiveWords_eq (xs ys : List Bool) :
    recursiveWords xs ys = transformWords xs ys := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [recursiveWords, transformWords, transformMul_correct,
        recursiveProduct_spec _ _ _ ((word_size xs).trans (le_max_left _ ys.length))
          ((word_size ys).trans (le_max_right xs.length _))]

theorem recursiveWords_correct (x y : ℤ) :
    recursiveWords (intBits x) (intBits y) = intBits (x*y) := by
  rw [recursiveWords_eq, transformWords_correct]


def padded : ℕ → List Bool → List Bool
  | 0, _ => []
  | w+1, xs => xs.headD false :: padded w xs.tail

theorem padded_value (w : ℕ) (xs : List Bool) :
    value (padded w xs) = value (xs.take w) := by
  induction w generalizing xs with
  | zero => rfl
  | succ w ih => cases xs <;> simp [padded, value, ih]

theorem padded_length (w : ℕ) (xs : List Bool) : (padded w xs).length = w := by
  induction w generalizing xs <;> simp_all [padded]

open Cmd in
def scanStep : Cmd :=
  branch 0 (push 1 false) (push 1 false) (push 1 true) ;; pop 0 ;; pop 2

theorem scanStep_runs (σ : Cmd.Store) (xs ys clk : List Bool) (b : Bool) :
    Cmd.Runs scanStep (incStore σ xs ys (b :: clk)) 4
      (incStore σ xs.tail (xs.headD false :: ys) clk) := by
  have read : Cmd.Runs (Cmd.branch 0 (.push 1 false) (.push 1 false) (.push 1 true))
      (incStore σ xs ys (b :: clk)) 2
      (incStore σ xs (xs.headD false :: ys) (b :: clk)) := by
    apply Cmd.Runs.branch (T := 1)
    have hh := Cmd.Runs.push (σ := incStore σ xs ys (b :: clk)) (r := 1) (a := xs.headD false)
    cases xs with
    | nil => simpa [Cmd.select] using hh
    | cons a xs => cases a <;> simpa [Cmd.select] using hh
  simpa [scanStep] using read.seq ((Cmd.Runs.pop (r := 0)).seq (Cmd.Runs.pop (r := 2)))

def scanMachine : Cmd := Cmd.loop 2 scanStep

theorem scanMachine_runs (σ : Cmd.Store) (xs ys clk : List Bool) :
    Cmd.Runs scanMachine (incStore σ xs ys clk) (5 * clk.length + 1)
      (incStore σ (xs.drop clk.length) ((padded clk.length xs).reverse ++ ys) []) := by
  induction clk generalizing xs ys with
  | nil => simpa [padded, scanMachine] using
      (Cmd.Runs.done (c := scanStep) (r := 2) (σ := incStore σ xs ys []) rfl)
  | cons b clk ih =>
    have step := scanStep_runs σ xs ys clk b
    have recRun := ih xs.tail (xs.headD false :: ys)
    refine (Cmd.Runs.again (by simp) step recRun).mono ?_ |>.congr ?_
    · simp only [List.length_cons]; omega
    · cases xs <;> simp [padded, List.reverse_cons, List.append_assoc]

def packed : ℕ → ℕ → List Bool → List Bool
  | _, 0, _ => []
  | w, n+1, xs => padded w xs ++ packed w n (xs.drop w)

theorem padded_add (w m : ℕ) (xs : List Bool) :
    padded (w+m) xs = padded w xs ++ padded m (xs.drop w) := by
  induction w generalizing xs with
  | zero => simp [padded]
  | succ w ih => cases xs <;> simp [Nat.succ_add, padded, ih]

theorem packed_eq (w n : ℕ) (xs : List Bool) : packed w n xs = padded (w*n) xs := by
  induction n generalizing xs with
  | zero => simp [packed, padded]
  | succ n ih => rw [packed, ih, Nat.mul_succ, Nat.add_comm, padded_add]

theorem scanDigits_packed (w n : ℕ) (xs : List Bool) :
    scanDigits w n (packed w n xs) = scanDigits w n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have take (ys : List Bool) : (padded w xs ++ ys).take w = padded w xs := by
      simpa only [padded_length] using @List.take_left Bool (padded w xs) ys
    have drop (ys : List Bool) : (padded w xs ++ ys).drop w = ys := by
      simpa only [padded_length] using @List.drop_left Bool (padded w xs) ys
    simp only [packed, scanDigits, take, drop, padded_value, ih]

def packMachine : Cmd := Cmd.seq scanMachine (Cmd.drain 1 0)

theorem packMachine_runs (σ : Cmd.Store) (w n : ℕ) (xs clk : List Bool)
    (hc : clk.length = w*n) (hx : xs.length ≤ w*n) :
    Cmd.Runs packMachine (incStore σ xs [] clk) (9*(w*n)+2)
      (incStore σ (packed w n xs) [] []) := by
  have a := scanMachine_runs σ xs [] clk
  rw [hc, List.drop_eq_nil_of_le hx, List.append_nil] at a
  have b := Cmd.drain_runs (a := 1) (b := 0) (by decide)
    (incStore σ [] (padded (w*n) xs).reverse [])
  simp only [incStore_one, incStore_zero, incStore_update_one, incStore_update_zero,
    List.reverse_reverse, List.append_nil, List.length_reverse, padded_length] at b
  rw [packed_eq]
  exact (a.seq b).mono (by omega)

theorem packMachine_level (σ : Cmd.Store) (n : ℕ) (xs clk : List Bool)
    (hc : clk.length = 2^blockLevel n * 2^blockLevel n) (hx : xs.length ≤ n) :
    Cmd.Runs packMachine (incStore σ xs [] clk) (36*(n+1)+2)
      (incStore σ (packed (2^blockLevel n) (2^blockLevel n) xs) [] []) := by
  have h : n ≤ 2^blockLevel n * 2^blockLevel n := by
    rw [← pow_add]
    apply (Nat.lt_size_self n).le.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold blockLevel
    omega
  exact (packMachine_runs σ _ _ xs clk hc (hx.trans h)).mono
    (by have := blockLevel_capacity n; omega)

def clockLoop : Cmd := Cmd.loop 5 (Cmd.seq (Cmd.copy 3 2 4) (Cmd.pop 5))

theorem clockLoop_runs (σ : Cmd.Store) (ht : σ 4 = []) :
    ∃ clk : List Bool, clk.length = (σ 5).length * (σ 3).length + (σ 2).length ∧
      Cmd.Runs clockLoop σ ((σ 5).length * (9*(σ 3).length+4)+1)
        (Function.update (Function.update σ 5 []) 2 clk) := by
  generalize h : σ 5 = l
  induction l generalizing σ with
  | nil =>
    refine ⟨σ 2, by simp, ?_⟩
    rw [← h, Function.update_eq_self, Function.update_eq_self]
    simpa [h, clockLoop] using (Cmd.Runs.done (c := Cmd.seq (Cmd.copy 3 2 4) (Cmd.pop 5)) h)
  | cons b l ih =>
    have body := (Cmd.copy_runs (a := 3) (b := 2) (t := 4)
      (by decide) (by decide) (by decide) σ ht).seq (Cmd.Runs.pop (r := 5))
    simp [h] at body
    obtain ⟨clk, he, hr⟩ := ih (Function.update (Function.update σ 2 (σ 3 ++ σ 2)) 5 l)
      (by simp [ht]) (by simp)
    simp at he hr
    refine ⟨clk, by simp [he, Nat.succ_mul]; omega, ?_⟩
    refine (Cmd.Runs.again (by simp [h]) body hr).mono ?_ |>.congr ?_
    · simp only [List.length_cons, Nat.succ_mul]; omega
    · funext r
      by_cases a : r = 2
      · subst r; simp
      · simp [a, Function.update]

def prepareBlocks : Cmd := Cmd.seq clockLoop packMachine

theorem prepareBlocks_runs (σ : Cmd.Store) (xs : List Bool) (w : ℕ)
    (h3 : (σ 3).length = w) (h4 : σ 4 = []) (h5 : (σ 5).length = w)
    (hx : xs.length ≤ w*w) :
    Cmd.Runs prepareBlocks (incStore σ xs [] []) (18*(w*w)+4*w+3)
      (incStore (Function.update σ 5 []) (packed w w xs) [] []) := by
  obtain ⟨clk, he, hr⟩ := clockLoop_runs (incStore σ xs [] []) (by simpa [incStore] using h4)
  have h3' : (incStore σ xs [] [] 3).length = w := h3
  have h5' : (incStore σ xs [] [] 5).length = w := h5
  rw [h3', h5', incStore_two, List.length_nil, Nat.add_zero] at he
  rw [h3', h5'] at hr
  have e : Function.update (incStore σ xs [] []) 5 [] =
      incStore (Function.update σ 5 []) xs [] [] := by
    funext r
    by_cases h : r = 5 <;> simp [incStore, Function.update, h]
  rw [e, incStore_update_two] at hr
  exact (hr.seq (packMachine_runs _ w w xs clk he hx)).mono (by nlinarith)

theorem prepareBlocks_level (σ : Cmd.Store) (xs : List Bool) (n : ℕ)
    (h3 : (σ 3).length = 2^blockLevel n) (h4 : σ 4 = [])
    (h5 : (σ 5).length = 2^blockLevel n) (hx : xs.length ≤ n) :
    Cmd.Runs prepareBlocks (incStore σ xs [] []) (88*(n+1)+3)
      (incStore (Function.update σ 5 []) (packed (2^blockLevel n) (2^blockLevel n) xs) [] []) := by
  have h : n ≤ 2^blockLevel n * 2^blockLevel n := by
    rw [← pow_add]
    apply (Nat.lt_size_self n).le.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold blockLevel
    omega
  apply (prepareBlocks_runs σ xs _ h3 h4 h5 (hx.trans h)).mono
  have hs : 1 ≤ 2^blockLevel n := Nat.one_le_pow _ _ (by decide)
  nlinarith [blockLevel_capacity n, Nat.mul_le_mul_left (2^blockLevel n) hs]

/-- 6 holds the remaining length, 7 the quotient, 3 the width and 5 a temporary copy. -/
def widthStore (σ : Cmd.Store) (a b c d : List Bool) : Cmd.Store :=
  fun r => if r = 6 then a else if r = 7 then b else if r = 3 then c else if r = 5 then d else σ r

@[simp] theorem width_get6 (σ : Cmd.Store) (a b c d : List Bool) :
    widthStore σ a b c d 6 = a := rfl
@[simp] theorem width_put6 (σ : Cmd.Store) (a b c d z : List Bool) :
    Function.update (widthStore σ a b c d) 6 z = widthStore σ z b c d := by
  funext j
  by_cases h : j = 6
  · subst j; simp
  · simp [widthStore, h]

@[simp] theorem width_get7 (σ : Cmd.Store) (a b c d : List Bool) :
    widthStore σ a b c d 7 = b := rfl
@[simp] theorem width_put7 (σ : Cmd.Store) (a b c d z : List Bool) :
    Function.update (widthStore σ a b c d) 7 z = widthStore σ a z c d := by
  funext j
  by_cases h : j = 7
  · subst j; simp
  · simp [widthStore, h]

@[simp] theorem width_get3 (σ : Cmd.Store) (a b c d : List Bool) :
    widthStore σ a b c d 3 = c := rfl
@[simp] theorem width_put3 (σ : Cmd.Store) (a b c d z : List Bool) :
    Function.update (widthStore σ a b c d) 3 z = widthStore σ a b z d := by
  funext j
  by_cases h : j = 3
  · subst j; simp
  · simp [widthStore, h]

@[simp] theorem width_get5 (σ : Cmd.Store) (a b c d : List Bool) :
    widthStore σ a b c d 5 = d := rfl
@[simp] theorem width_put5 (σ : Cmd.Store) (a b c d z : List Bool) :
    Function.update (widthStore σ a b c d) 5 z = widthStore σ a b c z := by
  funext j
  by_cases h : j = 5
  · subst j; simp
  · simp [widthStore, h]

@[simp] theorem width_get4 (σ : Cmd.Store) (a b c d : List Bool) :
    widthStore σ a b c d 4 = σ 4 := rfl

open Cmd in
def quarterBody : Cmd :=
  (pop 6 ;; pop 6 ;; pop 6) ;; branch 6 skip (pop 6 ;; push 7 false) (pop 6 ;; push 7 false)

def quarter : Cmd := Cmd.loop 6 quarterBody

theorem quarter_runs (σ : Cmd.Store) (xs ys w : List Bool) :
    Cmd.Runs quarter (widthStore σ xs ys w []) (7*xs.length+1)
      (widthStore σ [] (List.replicate (xs.length/4) false ++ ys) w []) := by
  induction xs using WellFounded.induction (measure (@List.length Bool)).wf generalizing ys with
  | _ xs ih =>
    cases xs with
    | nil => exact Cmd.Runs.done rfl
    | cons a xs =>
      have pops := (Cmd.Runs.pop (σ := widthStore σ (a::xs) ys w []) (r := 6)).seq
        ((Cmd.Runs.pop (r := 6)).seq (Cmd.Runs.pop (r := 6)))
      simp at pops
      have short (h : xs.tail.tail = []) :
          Cmd.Runs quarter (widthStore σ (a::xs) ys w []) 6 (widthStore σ [] ys w []) := by
        rw [h] at pops
        have body : Cmd.Runs quarterBody (widthStore σ (a::xs) ys w []) 4
            (widthStore σ [] ys w []) := by
          unfold quarterBody
          refine pops.seq (Cmd.Runs.branch (T := 0) ?_)
          exact Cmd.Runs.skip
        exact Cmd.Runs.again (by simp) body (Cmd.Runs.done rfl)
      cases xs with
      | nil => norm_num; apply (short rfl).mono; decide
      | cons b xs =>
        cases xs with
        | nil => norm_num; apply (short rfl).mono; decide
        | cons c xs =>
          cases xs with
          | nil => norm_num; apply (short rfl).mono; decide
          | cons d xs =>
            have last : Cmd.Runs (Cmd.branch 6 .skip (.seq (.pop 6) (.push 7 false))
                (.seq (.pop 6) (.push 7 false))) (widthStore σ (d::xs) ys w []) 3
                (widthStore σ xs (false::ys) w []) := by
              apply Cmd.Runs.branch (T := 2)
              have t := (Cmd.Runs.pop (σ := widthStore σ (d::xs) ys w []) (r := 6)).seq
                (Cmd.Runs.push (r := 7) (a := false))
              cases d <;> simpa [Cmd.select] using t
            have body := pops.seq last
            have recRun := ih xs (by change xs.length < (a::b::c::d::xs).length; simp; omega) (false::ys)
            refine (Cmd.Runs.again (by simp) body recRun).mono ?_ |>.congr ?_
            · simp; omega
            · simp only [List.length_cons]
              rw [show (xs.length+1+1+1+1)/4 = xs.length/4+1 by omega,
                List.replicate_succ', List.append_assoc, List.singleton_append]

theorem level_quarter (n : ℕ) (h : 0 < n) :
    blockLevel n = blockLevel (n/4) + 1 := by
  have hs : (n/4).size + 2 ≥ n.size := by
    rw [ge_iff_le, Nat.size_le, pow_add]
    have := Nat.lt_size_self (n/4)
    omega
  have hp := Nat.size_pos.mpr h
  unfold blockLevel
  by_cases hn : n < 4
  · rw [Nat.div_eq_of_lt hn, Nat.size_zero] at hs ⊢
    omega
  have ht : 2 ≤ n.size := Nat.lt_size.mpr (by omega : 2^1 ≤ n)
  have hl : (n/4).size ≤ n.size - 2 := by
    rw [Nat.size_le, Nat.div_lt_iff_lt_mul (by decide)]
    have he : 2^(n.size-2)*4 = 2^n.size := by
      rw [show 4 = 2^2 by decide, ← pow_add, Nat.sub_add_cancel ht]
    rw [he]
    exact Nat.lt_size_self n
  omega

open Cmd in
def widthBody : Cmd := quarter ;; drain 7 6 ;; copy 3 5 4 ;; drain 5 3

theorem widthBody_runs (σ : Cmd.Store) (ht : σ 4 = []) (xs w : List Bool) :
    Cmd.Runs widthBody (widthStore σ xs [] w [] )
      (7*xs.length + 4*(xs.length/4) + 13*w.length + 5)
      (widthStore σ (List.replicate (xs.length/4) false) [] (w.reverse ++ w) []) := by
  have a := quarter_runs σ xs [] w
  simp only [List.append_nil] at a
  have b := Cmd.drain_runs (a := 7) (b := 6) (by decide)
    (widthStore σ [] (List.replicate (xs.length/4) false) w [])
  simp at b
  have c := Cmd.copy_runs (a := 3) (b := 5) (t := 4) (by decide) (by decide) (by decide)
    (widthStore σ (List.replicate (xs.length/4) false) [] w []) (by simp [ht])
  simp at c
  have d := Cmd.drain_runs (a := 5) (b := 3) (by decide)
    (widthStore σ (List.replicate (xs.length/4) false) [] w w)
  simp at d
  exact (a.seq (b.seq (c.seq d))).mono (by omega)

theorem widthLoop_runs (σ : Cmd.Store) (ht : σ 4 = []) (xs w : List Bool) :
    ∃ v : List Bool, v.length = 2^blockLevel xs.length * w.length ∧
      Cmd.Runs (Cmd.loop 6 widthBody) (widthStore σ xs [] w [])
        (20*xs.length + 13*(v.length-w.length)+1) (widthStore σ [] [] v []) := by
  induction xs using WellFounded.induction (measure (@List.length Bool)).wf generalizing w with
  | _ xs ih =>
    by_cases he : xs = []
    · subst xs
      refine ⟨w, by simp [blockLevel], ?_⟩
      simpa using (Cmd.Runs.done (σ := widthStore σ [] [] w []) (r := 6) (c := widthBody) rfl)
    have hp : 0 < xs.length := List.length_pos_of_ne_nil he
    obtain ⟨v, hv, hr⟩ := ih (List.replicate (xs.length/4) false)
      (by change (List.replicate _ _).length < xs.length; rw [List.length_replicate]; omega)
      (w.reverse ++ w)
    simp only [List.length_replicate, List.length_append, List.length_reverse] at hv hr
    refine ⟨v, ?_, ?_⟩
    · rw [hv, level_quarter _ hp, pow_succ]
      ring
    · have hl : w.length+w.length ≤ v.length := by
        rw [hv]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      apply (Cmd.Runs.again (by simp [he]) (widthBody_runs σ ht xs w) hr).mono
      omega

open Cmd in
def sizeAndPack : Cmd :=
  (copy 0 6 4 ;; push 3 false ;; loop 6 widthBody ;; copy 3 5 4) ;; prepareBlocks

theorem width_inc (σ : Cmd.Store) (a b c d xs : List Bool) :
    widthStore (incStore σ xs [] []) a b c d =
      incStore (widthStore σ a b c d) xs [] [] := by
  funext r
  by_cases h : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h2 : r = 2
  · subst r; rfl
  simp [widthStore, incStore, h, h1, h2]

theorem sizeAndPack_runs (σ : Cmd.Store) (ht : σ 4 = []) (xs : List Bool) :
    ∃ w : List Bool, w.length = 2^blockLevel xs.length ∧
      Cmd.Runs sizeAndPack (incStore (widthStore σ [] [] [] []) xs [] [])
        (205*(xs.length+1)+7)
        (incStore (widthStore σ [] [] w [])
          (packed w.length w.length xs) [] []) := by
  let τ := incStore σ xs [] []
  have h4 : τ 4 = [] := ht
  have a := Cmd.copy_runs (a := 0) (b := 6) (t := 4) (by decide) (by decide) (by decide)
    (widthStore τ [] [] [] []) (by simp [h4])
  have h0 : widthStore τ [] [] [] [] 0 = xs := rfl
  simp only [h0, width_get6, List.append_nil, width_put6] at a
  have b := Cmd.Runs.push (σ := widthStore τ xs [] [] []) (r := 3) (a := false)
  simp at b
  obtain ⟨w, hw, c⟩ := widthLoop_runs τ h4 xs [false]
  simp at hw
  have d := Cmd.copy_runs (a := 3) (b := 5) (t := 4) (by decide) (by decide) (by decide)
    (widthStore τ [] [] w []) (by simp [h4])
  simp at d
  have prefixRun := a.seq (b.seq (c.seq d))
  unfold τ at prefixRun
  rw [width_inc, width_inc] at prefixRun
  have pack := prepareBlocks_level (widthStore σ [] [] w w) xs xs.length
    (by simp [hw]) (by simp [ht]) (by simp [hw]) le_rfl
  rw [width_put5, ← hw] at pack
  refine ⟨w, hw, ?_⟩
  apply (prefixRun.seq pack).mono
  have cap := blockLevel_capacity xs.length
  rw [← hw] at cap
  simp only [List.length_cons, List.length_nil]
  have := Nat.le_mul_of_pos_left w.length (show 0 < w.length by rw [hw]; positivity)
  omega

theorem sizeAndPack_affordable (σ : Cmd.Store) (ht : σ 4 = []) :
    ∃ W : List Bool → List Bool, (∀ xs, (W xs).length = 2^blockLevel xs.length) ∧
      Cmd.Affordable sizeAndPack List.length (fun _ => 1)
        (fun xs => incStore (widthStore σ [] [] [] []) xs [] [])
        (fun xs => incStore (widthStore σ [] [] (W xs) [])
          (packed (W xs).length (W xs).length xs) [] []) := by
  choose W hw hr using sizeAndPack_runs σ ht
  refine ⟨W, hw, 0, Budget.unit.scale 212 (by norm_num), fun xs =>
    ⟨_, ?_, hr xs⟩⟩
  simp [Budget.soft_scale, Budget.soft_unit]
  linarith [Nat.cast_nonneg (α := ℝ) xs.length]
end EntropyFiber.Multiply
