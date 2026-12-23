module

public import EntropyFiber.FitSystem
public import EntropyFiber.Eliminate
public import EntropyFiber.Division
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bit lengths and machine cost of elimination (main.pdf, Sections 9.8–9.10)

For a fixed model, face basis, rational weights and active coordinate,
`fitPolynomial` gives a single machine program with signed integer output registers.
It substitutes the input in the augmented system, runs bounded Buchberger elimination,
removes repeated factors by division by the gcd with the derivative, and clears
denominators. The output is nonzero and square-free over ℚ. For every matching face
and fit it has positive degree and vanishes at the fitted coordinate.

The degree bound, register layout, linear coefficient length factor and soft time
budget are all fixed before the input is supplied.
-/

@[expose] public section

namespace EntropyFiber.ElimCost

open EntropyFiber.Division

/-! ## Helper constructors for `Division.Fraction` -/

def fracZero : Fraction := ⟨0, 1, Nat.one_pos⟩
def fracOne : Fraction := ⟨1, 1, Nat.one_pos⟩
def fracOfInt (z : ℤ) : Fraction := ⟨z, 1, Nat.one_pos⟩
def fracOfRat (q : ℚ) : Fraction := ⟨q.num, q.den, q.pos⟩

@[simp] theorem fracZero_value : fracZero.value = 0 := by simp [fracZero, Fraction.value]
@[simp] theorem fracOne_value : fracOne.value = 1 := by simp [fracOne, Fraction.value]
@[simp] theorem fracOfInt_value (z : ℤ) : (fracOfInt z).value = (z : ℚ) := by
  simp [fracOfInt, Fraction.value]
@[simp] theorem fracOfRat_value (q : ℚ) : (fracOfRat q).value = q := by
  simpa [fracOfRat, Fraction.value] using q.num_div_den

def safeDiv (x y : Fraction) : Fraction :=
  if h : y.num ≠ 0 then x.divide y h else fracZero

theorem safeDiv_eq {x y : Fraction} (hy : y.num ≠ 0) : safeDiv x y = x.divide y hy :=
  dite_eq_left hy

theorem safeDiv_value {x y : Fraction} (hy : y.num ≠ 0) :
    (safeDiv x y).value = x.value / y.value := by
  rw [safeDiv_eq hy, Fraction.divide_value]

theorem num_eq_zero_iff_value_eq_zero (x : Fraction) : x.num = 0 ↔ x.value = 0 := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt x.positive)
  simp [Fraction.value, div_eq_zero_iff, hd]

theorem safeDiv_bits (x y : Fraction) : (safeDiv x y).bits ≤ 2 * (x.bits + y.bits) := by
  unfold safeDiv
  split_ifs with h
  · exact (Fraction.arithmetic_bits x y).2.2.2 h
  · have hx : 0 < x.bits := by simp [Fraction.bits, length_intBits]
    simp [fracZero, Fraction.bits, length_intBits]
    omega

theorem fracOfInt_bits (z : ℤ) : (fracOfInt z).bits = (intBits z).length + 2 := by
  simp [fracOfInt, Fraction.bits, length_intBits]

theorem intBits_len_le_inputLength {s : ℕ} (b : RHS s) (idx : Fin s) :
    (intBits (b idx)).length ≤ inputLength b := by
  unfold inputLength
  rw [length_intBits]
  exact Finset.single_le_sum (f := fun i : Fin s => 1 + max 1 (b i).natAbs.size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)

/-! ## Section 1: Fixed-register rational programs (`RatProg`) -/

/-- Straight-line rational programs with exact zero-testing branches on a fixed register file
`Fin R` of `Fraction`s, with read-only access to the `s` input integers `b : RHS s`. -/
inductive RatProg (s R : ℕ) where
  | skip : RatProg s R
  | seq (p q : RatProg s R) : RatProg s R
  | loadConst (dst : Fin R) (q : Fraction) : RatProg s R
  | loadInput (dst : Fin R) (idx : Fin s) : RatProg s R
  | copy (src dst : Fin R) : RatProg s R
  | loadNum (src dst : Fin R) : RatProg s R
  | loadDen (src dst : Fin R) : RatProg s R
  | add (a b dst : Fin R) : RatProg s R
  | sub (a b dst : Fin R) : RatProg s R
  | mul (a b dst : Fin R) : RatProg s R
  | div (a b dst : Fin R) : RatProg s R
  | branchZero (r : Fin R) (ifZero ifNonzero : RatProg s R) : RatProg s R

namespace RatProg

variable {s R : ℕ}

/-- Execute a `RatProg` on a register file `Fin R → Fraction`. -/
def eval : RatProg s R → RHS s → (Fin R → Fraction) → (Fin R → Fraction)
  | .skip, _, reg => reg
  | .seq p q, b, reg => eval q b (eval p b reg)
  | .loadConst dst q, _, reg => Function.update reg dst q
  | .loadInput dst idx, b, reg => Function.update reg dst (fracOfInt (b idx))
  | .copy src dst, _, reg => Function.update reg dst (reg src)
  | .loadNum src dst, _, reg => Function.update reg dst (fracOfInt (reg src).num)
  | .loadDen src dst, _, reg => Function.update reg dst (fracOfInt (reg src).den)
  | .add a b dst, _, reg => Function.update reg dst ((reg a).add (reg b))
  | .sub a b dst, _, reg => Function.update reg dst ((reg a).sub (reg b))
  | .mul a b dst, _, reg => Function.update reg dst ((reg a).mul (reg b))
  | .div a b dst, _, reg => Function.update reg dst (safeDiv (reg a) (reg b))
  | .branchZero r z nz, b, reg =>
      if (reg r).num = 0 then eval z b reg else eval nz b reg

/-- Every executed division has a nonzero divisor. -/
def Safe : RatProg s R → RHS s → (Fin R → Fraction) → Prop
  | .skip, _, _ => True
  | .seq p q, b, reg => Safe p b reg ∧ Safe q b (eval p b reg)
  | .loadConst _ _, _, _ => True
  | .loadInput _ _, _, _ => True
  | .copy _ _, _, _ => True
  | .loadNum _ _, _, _ => True
  | .loadDen _ _, _, _ => True
  | .add _ _ _, _, _ => True
  | .sub _ _ _, _, _ => True
  | .mul _ _ _, _, _ => True
  | .div _ b _, _, reg => (reg b).num ≠ 0
  | .branchZero r z nz, b, reg =>
      if (reg r).num = 0 then Safe z b reg else Safe nz b reg

/-- Sequence a list of `RatProg`s. -/
def seqList : List (RatProg s R) → RatProg s R
  | [] => .skip
  | p :: ps => .seq p (seqList ps)

@[simp] theorem eval_seqList_nil (b : RHS s) (reg : Fin R → Fraction) :
    eval (seqList []) b reg = reg := rfl

@[simp] theorem eval_seqList_cons (p : RatProg s R) (ps : List (RatProg s R))
    (b : RHS s) (reg : Fin R → Fraction) :
    eval (seqList (p :: ps)) b reg = eval (seqList ps) b (eval p b reg) := rfl

@[simp] theorem safe_seqList_nil (b : RHS s) (reg : Fin R → Fraction) :
    Safe (seqList []) b reg := trivial

@[simp] theorem safe_seqList_cons (p : RatProg s R) (ps : List (RatProg s R))
    (b : RHS s) (reg : Fin R → Fraction) :
    Safe (seqList (p :: ps)) b reg ↔ Safe p b reg ∧ Safe (seqList ps) b (eval p b reg) :=
  Iff.rfl

/-! ### Uniform bit-length growth (main.pdf, Section 9.9) -/

/-- Maximum bit length across all registers. -/
def maxBits (reg : Fin R → Fraction) : ℕ :=
  Finset.univ.sup fun r => (reg r).bits

theorem bits_le_maxBits (reg : Fin R → Fraction) (r : Fin R) :
    (reg r).bits ≤ maxBits reg :=
  Finset.le_sup (f := fun i => (reg i).bits) (Finset.mem_univ r)

theorem maxBits_update_le (reg : Fin R → Fraction) (dst : Fin R) (q : Fraction) :
    maxBits (Function.update reg dst q) ≤ max (maxBits reg) q.bits := by
  refine Finset.sup_le fun r _ => ?_
  by_cases h : r = dst
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact (bits_le_maxBits reg r).trans (le_max_left _ _)

/-- Multiplicative factor on bit lengths for a `RatProg` (depends only on the program). -/
def bitScale : RatProg s R → ℕ
  | .skip => 1
  | .seq p q => bitScale q * (bitScale p + 1)
  | .loadConst _ _ => 1
  | .loadInput _ _ => 1
  | .copy _ _ => 1
  | .loadNum _ _ => 1
  | .loadDen _ _ => 1
  | .add _ _ _ => 4
  | .sub _ _ _ => 4
  | .mul _ _ _ => 4
  | .div _ _ _ => 4
  | .branchZero _ z nz => max (bitScale z) (bitScale nz)

/-- Additive offset on bit lengths for a `RatProg` (depends only on the program). -/
def bitOffset : RatProg s R → ℕ
  | .skip => 0
  | .seq p q => bitScale q * bitOffset p + bitOffset q
  | .loadConst _ q => q.bits
  | .loadInput _ _ => 2
  | .copy _ _ => 0
  | .loadNum _ _ => 2
  | .loadDen _ _ => 2
  | .add _ _ _ => 0
  | .sub _ _ _ => 0
  | .mul _ _ _ => 0
  | .div _ _ _ => 0
  | .branchZero _ z nz => max (bitOffset z) (bitOffset nz)

/-- Every `RatProg` increases register bit lengths by at most a program-dependent affine factor. -/
theorem maxBits_eval (p : RatProg s R) (b : RHS s) (reg : Fin R → Fraction) :
    maxBits (eval p b reg) ≤ bitScale p * (maxBits reg + inputLength b) + bitOffset p := by
  induction p generalizing reg with
  | skip => simp [eval, bitScale, bitOffset]
  | seq p q ihp ihq =>
    simp only [eval, bitScale, bitOffset]
    have hp := ihp reg
    have hq := ihq (eval p b reg)
    calc maxBits (eval q b (eval p b reg))
        ≤ bitScale q * (maxBits (eval p b reg) + inputLength b) + bitOffset q := hq
      _ ≤ bitScale q * ((bitScale p * (maxBits reg + inputLength b) + bitOffset p) + inputLength b) +
            bitOffset q := by gcongr
      _ ≤ bitScale q * (bitScale p + 1) * (maxBits reg + inputLength b) +
            (bitScale q * bitOffset p + bitOffset q) := by
          have h1 : bitScale p * (maxBits reg + inputLength b) + bitOffset p + inputLength b ≤
              (bitScale p + 1) * (maxBits reg + inputLength b) + bitOffset p := by
            nlinarith
          have h2 := Nat.mul_le_mul_left (bitScale q) h1
          linarith
  | loadConst dst q =>
    simp only [eval, bitScale, bitOffset, one_mul]
    exact (maxBits_update_le reg dst q).trans (max_le (by omega) (by omega))
  | loadInput dst idx =>
    simp only [eval, bitScale, bitOffset, one_mul]
    have hlen := intBits_len_le_inputLength b idx
    have hb : (fracOfInt (b idx)).bits ≤ inputLength b + 2 := by
      rw [fracOfInt_bits]; omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | copy src dst =>
    simp only [eval, bitScale, bitOffset, one_mul, add_zero]
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) ((bits_le_maxBits reg src).trans (by omega)))
  | loadNum src dst =>
    simp only [eval, bitScale, bitOffset, one_mul]
    have h1 : (fracOfInt (reg src).num).bits ≤ maxBits reg + 2 := by
      rw [fracOfInt_bits]
      have := bits_le_maxBits reg src
      simp only [Fraction.bits] at this
      omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | loadDen src dst =>
    simp only [eval, bitScale, bitOffset, one_mul]
    have h1 : (fracOfInt (reg src).den).bits ≤ maxBits reg + 2 := by
      rw [fracOfInt_bits]
      have := bits_le_maxBits reg src
      simp only [Fraction.bits] at this
      omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | add a c dst =>
    simp only [eval, bitScale, bitOffset, add_zero]
    have h1 : ((reg a).add (reg c)).bits ≤ 4 * maxBits reg := by
      have := (Fraction.arithmetic_bits (reg a) (reg c)).1
      have ha := bits_le_maxBits reg a
      have hc := bits_le_maxBits reg c
      omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | sub a c dst =>
    simp only [eval, bitScale, bitOffset, add_zero]
    have h1 : ((reg a).sub (reg c)).bits ≤ 4 * maxBits reg := by
      have := (Fraction.arithmetic_bits (reg a) (reg c)).2.1
      have ha := bits_le_maxBits reg a
      have hc := bits_le_maxBits reg c
      omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | mul a c dst =>
    simp only [eval, bitScale, bitOffset, add_zero]
    have h1 : ((reg a).mul (reg c)).bits ≤ 4 * maxBits reg := by
      have := (Fraction.arithmetic_bits (reg a) (reg c)).2.2.1
      have ha := bits_le_maxBits reg a
      have hc := bits_le_maxBits reg c
      omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | div a c dst =>
    simp only [eval, bitScale, bitOffset, add_zero]
    have h1 : (safeDiv (reg a) (reg c)).bits ≤ 4 * maxBits reg := by
      have := safeDiv_bits (reg a) (reg c)
      have ha := bits_le_maxBits reg a
      have hc := bits_le_maxBits reg c
      omega
    exact (maxBits_update_le reg dst _).trans (max_le (by omega) (by omega))
  | branchZero r z nz ihz ihnz =>
    simp only [eval, bitScale, bitOffset]
    split_ifs
    · exact (ihz reg).trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_left _ _))
    · exact (ihnz reg).trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (le_max_right _ _)) (le_max_right _ _))

/-! ### Compilation of `RatProg` to `Cmd` (bit machine of Ticket 05 + EXT-08) -/

/-- Register index for the numerator of rational register `i`. -/
def numReg (s : ℕ) (i : Fin R) : ℕ := s + 1 + 2 * i.val

/-- Register index for the denominator of rational register `i`. -/
def denReg (s : ℕ) (i : Fin R) : ℕ := s + 1 + 2 * i.val + 1

/-- Base register index for scratch space (all registers `≥ workReg s R` are empty between
instructions). -/
def workReg (s R : ℕ) : ℕ := s + 1 + 2 * R

/-- Concrete machine store representing input `b` and rational register file `reg`. -/
def storeOf (s R : ℕ) (b : RHS s) (reg : Fin R → Fraction) : Cmd.Store := fun r =>
  if h1 : 1 ≤ r ∧ r ≤ s then
    load b r
  else if h2 : s + 1 ≤ r ∧ r < s + 1 + 2 * R then
    let idx : Fin R := ⟨(r - (s + 1)) / 2, by omega⟩
    if (r - (s + 1)) % 2 = 0 then intBits (reg idx).num else intBits (reg idx).den
  else
    []

theorem storeOf_input (b : RHS s) (reg : Fin R → Fraction) (idx : Fin s) :
    storeOf s R b reg (idx.val + 1) = intBits (b idx) := by
  have h1 : 1 ≤ idx.val + 1 ∧ idx.val + 1 ≤ s := ⟨by omega, idx.isLt⟩
  simp [storeOf, h1, load, idx.isLt]

theorem storeOf_numReg (b : RHS s) (reg : Fin R → Fraction) (i : Fin R) :
    storeOf s R b reg (numReg s i) = intBits (reg i).num := by
  have h1 : ¬ (1 ≤ numReg s i ∧ numReg s i ≤ s) := by unfold numReg; omega
  have h2 : s + 1 ≤ numReg s i ∧ numReg s i < s + 1 + 2 * R := by unfold numReg; omega
  have hsub : numReg s i - (s + 1) = 2 * i.val := by unfold numReg; omega
  have hdiv : (numReg s i - (s + 1)) / 2 = i.val := by rw [hsub]; omega
  have hmod : (numReg s i - (s + 1)) % 2 = 0 := by rw [hsub]; omega
  simp only [storeOf, dite_eq_right h1, dite_eq_left h2, ite_eq_left hmod]
  congr 1; apply congrArg Fraction.num; apply congrArg reg; exact Fin.ext hdiv

theorem storeOf_denReg (b : RHS s) (reg : Fin R → Fraction) (i : Fin R) :
    storeOf s R b reg (denReg s i) = intBits (reg i).den := by
  have h1 : ¬ (1 ≤ denReg s i ∧ denReg s i ≤ s) := by unfold denReg; omega
  have h2 : s + 1 ≤ denReg s i ∧ denReg s i < s + 1 + 2 * R := by unfold denReg; omega
  have hsub : denReg s i - (s + 1) = 2 * i.val + 1 := by unfold denReg; omega
  have hdiv : (denReg s i - (s + 1)) / 2 = i.val := by rw [hsub]; omega
  have hmod : (denReg s i - (s + 1)) % 2 ≠ 0 := by rw [hsub]; omega
  simp only [storeOf, dite_eq_right h1, dite_eq_left h2, ite_eq_right hmod]
  congr 1; exact congrArg (fun x : Fraction => (x.den : ℤ)) (congrArg reg (Fin.ext hdiv))

theorem storeOf_work (b : RHS s) (reg : Fin R → Fraction) {r : ℕ} (hr : workReg s R ≤ r) :
    storeOf s R b reg r = [] := by
  have h1 : ¬ (1 ≤ r ∧ r ≤ s) := by unfold workReg at hr; omega
  have h2 : ¬ (s + 1 ≤ r ∧ r < s + 1 + 2 * R) := by unfold workReg at hr; omega
  simp only [storeOf, dite_eq_right h1, dite_eq_right h2]

theorem storeOf_update (b : RHS s) (reg : Fin R → Fraction) (dst : Fin R) (q : Fraction) :
    Function.update
      (Function.update (storeOf s R b reg) (numReg s dst) (intBits q.num))
      (denReg s dst) (intBits q.den) =
    storeOf s R b (Function.update reg dst q) := by
  funext r
  by_cases hd : r = denReg s dst
  · subst hd
    rw [Function.update_self, storeOf_denReg, Function.update_self]
  · rw [Function.update_of_ne hd]
    by_cases hn : r = numReg s dst
    · subst hn
      rw [Function.update_self, storeOf_numReg, Function.update_self]
    · rw [Function.update_of_ne hn]
      simp only [storeOf]
      split_ifs with h1 h2 hmod
      · rfl
      · have hne : (⟨(r - (s + 1)) / 2, by omega⟩ : Fin R) ≠ dst := by
          intro heq
          have hv : (r - (s + 1)) / 2 = dst.val := congrArg Fin.val heq
          apply hn; unfold numReg; omega
        rw [Function.update_of_ne hne]
      · have hne : (⟨(r - (s + 1)) / 2, by omega⟩ : Fin R) ≠ dst := by
          intro heq
          have hv : (r - (s + 1)) / 2 = dst.val := congrArg Fin.val heq
          apply hd; unfold denReg; omega
        rw [Function.update_of_ne hne]
      · rfl

/-! ### Low-level `Cmd` gadgets -/

/-- Push a fixed list of bits onto register `r` so that `l` ends up on top of `σ r`. -/
def pushBits (r : ℕ) : List Bool → Cmd
  | [] => .skip
  | a :: l => pushBits r l ;; .push r a

theorem pushBits_runs (r : ℕ) (l : List Bool) (σ : Cmd.Store) :
    Cmd.Runs (pushBits r l) σ l.length (Function.update σ r (l ++ σ r)) := by
  induction l generalizing σ with
  | nil => simp [pushBits, Cmd.Runs.skip]
  | cons a l ih =>
    have h1 := ih σ
    have h2 : Cmd.Runs (.push r a) (Function.update σ r (l ++ σ r)) 1
        (Function.update (Function.update σ r (l ++ σ r)) r (a :: (l ++ σ r))) := by
      simpa using (Cmd.Runs.push (r := r) (a := a) (σ := Function.update σ r (l ++ σ r)))
    rw [Function.update_idem] at h2
    simpa [pushBits, Nat.add_comm] using h1.seq h2

/-- Overwrite register `r` with a constant bit string `l`. -/
def writeConst (r : ℕ) (l : List Bool) : Cmd :=
  Cmd.clear r ;; pushBits r l

theorem writeConst_runs (r : ℕ) (l : List Bool) (σ : Cmd.Store) :
    Cmd.Runs (writeConst r l) σ (2 * (σ r).length + 1 + l.length) (Function.update σ r l) := by
  have h1 := Cmd.clear_runs r σ
  have h2 := pushBits_runs r l (Function.update σ r [])
  rw [Function.update_self, List.append_nil, Function.update_idem] at h2
  exact h1.seq h2

/-- Copy `src` to `dst` (overwriting `dst`), using empty `tmp`. -/
def copyTo (src dst tmp : ℕ) : Cmd :=
  if src = dst then .skip else Cmd.clear dst ;; Cmd.copy src dst tmp

theorem copyTo_runs {src dst tmp : ℕ} (h1 : src ≠ tmp) (h2 : dst ≠ tmp)
    (σ : Cmd.Store) (ht : σ tmp = []) :
    Cmd.Runs (copyTo src dst tmp) σ
      (2 * (σ dst).length + 1 + (9 * (σ src).length + 2))
      (Function.update σ dst (σ src)) := by
  unfold copyTo
  split_ifs with heq
  · subst heq
    rw [Function.update_eq_self]
    exact Cmd.Runs.skip.mono (Nat.zero_le _)
  · have hc := Cmd.clear_runs dst σ
    have hsrc : Function.update σ dst [] src = σ src := Function.update_of_ne heq [] σ
    have htmp : Function.update σ dst [] tmp = [] := by
      rw [Function.update_of_ne h2.symm]; exact ht
    have hcp := Cmd.copy_runs heq h1 h2 (Function.update σ dst []) htmp
    rw [Function.update_self, List.append_nil, hsrc, Function.update_idem] at hcp
    exact hc.seq hcp

/-- Initialize `storeOf s R b (fun _ => fracZero)` from `load b`. -/
def initRegs (s : ℕ) : (R : ℕ) → Cmd
  | 0 => .skip
  | R + 1 =>
      initRegs s R ;;
      pushBits (s + 1 + 2 * R) (intBits 0) ;;
      pushBits (s + 1 + 2 * R + 1) (intBits 1)

theorem initRegs_runs (s R : ℕ) (b : RHS s) :
    Cmd.Runs (initRegs s R) (load b) (4 * R) (storeOf s R b (fun _ => fracZero)) := by
  induction R with
  | zero =>
    refine Cmd.Runs.skip.congr ?_
    funext r
    simp only [storeOf]
    by_cases h1 : 1 ≤ r ∧ r ≤ s
    · rw [dite_eq_left h1]
    · have h2 : ¬ (s + 1 ≤ r ∧ r < s + 1 + 2 * 0) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
      by_cases hr : r = 0
      · subst hr; simp [load]
      · exact load_beyond b (by omega)
  | succ R ih =>
    have h1 := ih
    have h0_empty : storeOf s R b (fun _ => fracZero) (s + 1 + 2 * R) = [] :=
      storeOf_work b _ (by unfold workReg; omega)
    have h1_empty :
        Function.update (storeOf s R b (fun _ => fracZero)) (s + 1 + 2 * R) (intBits 0)
          (s + 1 + 2 * R + 1) = [] := by
      rw [Function.update_of_ne (by omega)]
      exact storeOf_work b _ (by unfold workReg; omega)
    have hp0 := pushBits_runs (s + 1 + 2 * R) (intBits 0) (storeOf s R b (fun _ => fracZero))
    rw [h0_empty, List.append_nil] at hp0
    have hp1 := pushBits_runs (s + 1 + 2 * R + 1) (intBits 1)
      (Function.update (storeOf s R b (fun _ => fracZero)) (s + 1 + 2 * R) (intBits 0))
    rw [h1_empty, List.append_nil] at hp1
    have hlen0 : (intBits 0).length = 2 := by simp [length_intBits]
    have hlen1 : (intBits 1).length = 2 := by simp [length_intBits]
    have htot := (h1.seq (hp0.seq hp1)).mono (T := 4 * (R + 1)) (by rw [hlen0, hlen1]; omega)
    refine htot.congr ?_
    funext r
    by_cases hA : r = s + 1 + 2 * R + 1
    · subst hA
      rw [Function.update_self]
      have := storeOf_denReg (R := R + 1) b (fun _ => fracZero) ⟨R, Nat.lt_succ_self R⟩
      simpa [denReg, fracZero] using this.symm
    · rw [Function.update_of_ne hA]
      by_cases hB : r = s + 1 + 2 * R
      · subst hB
        rw [Function.update_self]
        have := storeOf_numReg (R := R + 1) b (fun _ => fracZero) ⟨R, Nat.lt_succ_self R⟩
        simpa [numReg, fracZero] using this.symm
      · rw [Function.update_of_ne hB]
        simp only [storeOf]
        split_ifs with c1 c2 c3 c4 c5
        all_goals first | rfl | omega

/-- Exact zero test on `intBits x` in O(1) steps, preserving the register untouched. -/
def zeroBranchCmd (r : ℕ) (ifZero ifNonzero : Cmd) : Cmd :=
  Cmd.branch r .skip
    (Cmd.pop r ;; Cmd.branch r .skip
      (Cmd.pop r ;; Cmd.branch r
        (Cmd.push r false ;; Cmd.push r false ;; ifZero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
      (Cmd.push r false ;; ifNonzero))
    ifNonzero

theorem intBits_cases (z : ℤ) :
    (z = 0 ∧ intBits z = [false, false]) ∨
    (z ≠ 0 ∧ ((∃ l, intBits z = true :: l) ∨
      (∃ l, intBits z = false :: true :: l) ∨
      (∃ b l, intBits z = false :: false :: b :: l))) := by
  by_cases hz : z = 0
  · left; exact ⟨hz, by subst hz; rfl⟩
  · right
    by_cases hneg : z < 0
    · refine ⟨hz, Or.inl ⟨natBits z.natAbs, ?_⟩⟩
      simp [intBits, hneg]
    · have hpos : z.natAbs ≠ 0 := by omega
      have hnb : natBits z.natAbs = z.natAbs.bits := by simp [natBits, hpos]
      have hne : z.natAbs.bits ≠ [] := by
        intro h
        have := value_bits z.natAbs
        rw [h] at this
        simp [value] at this
        omega
      match hbits : z.natAbs.bits with
      | [] => exact absurd hbits hne
      | true :: l =>
        refine ⟨hz, Or.inr (Or.inl ⟨l, ?_⟩)⟩
        simp [intBits, hneg, hnb, hbits]
      | false :: [] =>
        have := value_bits z.natAbs
        rw [hbits] at this
        simp [value, Nat.bit] at this
        omega
      | false :: b :: l =>
        refine ⟨hz, Or.inr (Or.inr ⟨b, l, ?_⟩)⟩
        simp [intBits, hneg, hnb, hbits]

theorem zeroBranchCmd_runs {r : ℕ} {ifZero ifNonzero : Cmd} {σ τ : Cmd.Store} {z : ℤ} {T : ℕ}
    (hr : σ r = intBits z)
    (hrun : Cmd.Runs (if z = 0 then ifZero else ifNonzero) σ T τ) :
    Cmd.Runs (zeroBranchCmd r ifZero ifNonzero) σ (T + 7) τ := by
  rcases intBits_cases z with ⟨rfl, hbits⟩ | ⟨hz, ⟨l, hbits⟩ | ⟨l, hbits⟩ | ⟨b, l, hbits⟩⟩
  · simp only [ite_true] at hrun
    have hrest : Function.update (Function.update (Function.update (Function.update σ r [false]) r []) r [false]) r [false, false] = σ := by
      simp [Function.update_idem, hr, hbits]
    have hpop1 : Cmd.Runs (Cmd.pop r) σ 1 (Function.update σ r [false]) := by
      simpa [hr, hbits] using (Cmd.Runs.pop (r := r) (σ := σ))
    have hpop2 : Cmd.Runs (Cmd.pop r) (Function.update σ r [false]) 1
        (Function.update (Function.update σ r [false]) r []) := by
      simpa using (Cmd.Runs.pop (r := r) (σ := Function.update σ r [false]))
    have hpush1 : Cmd.Runs (Cmd.push r false)
        (Function.update (Function.update σ r [false]) r []) 1
        (Function.update (Function.update (Function.update σ r [false]) r []) r [false]) := by
      simpa using (Cmd.Runs.push (r := r) (a := false)
        (σ := Function.update (Function.update σ r [false]) r []))
    have hpush2 : Cmd.Runs (Cmd.push r false)
        (Function.update (Function.update (Function.update σ r [false]) r []) r [false]) 1 σ := by
      have h := Cmd.Runs.push (r := r) (a := false)
        (σ := Function.update (Function.update (Function.update σ r [false]) r []) r [false])
      simp only [Function.update_self] at h
      exact h.congr hrest
    have hinner : Cmd.Runs (Cmd.branch r
        (Cmd.push r false ;; Cmd.push r false ;; ifZero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (Function.update (Function.update σ r [false]) r []) (T + 3) τ := by
      have hb : Cmd.Runs (Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
          (Function.update (Function.update σ r [false]) r []) ((1 + (1 + T)) + 1) τ := by
        refine Cmd.Runs.branch ?_
        simp only [Function.update_self, Cmd.select]
        exact hpush1.seq (hpush2.seq hrun)
      exact hb.mono (by omega)
    have hmid : Cmd.Runs (Cmd.branch r .skip
        (Cmd.pop r ;; Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (Cmd.push r false ;; ifNonzero))
        (Function.update σ r [false]) (T + 5) τ := by
      have hb := Cmd.Runs.branch (r := r) (e := .skip)
        (z := Cmd.pop r ;; Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (o := Cmd.push r false ;; ifNonzero)
        (σ := Function.update σ r [false]) (T := 1 + (T + 3)) (τ := τ) (by
          simp only [Function.update_self, Cmd.select]
          exact hpop2.seq hinner)
      exact hb.mono (by omega)
    have htop := Cmd.Runs.branch (r := r) (e := .skip)
      (z := Cmd.pop r ;; Cmd.branch r .skip
        (Cmd.pop r ;; Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (Cmd.push r false ;; ifNonzero))
      (o := ifNonzero) (σ := σ) (T := 1 + (T + 5)) (τ := τ) (by
        rw [hr, hbits]; dsimp [Cmd.select]
        exact hpop1.seq hmid)
    exact htop.mono (by omega)
  · simp only [hz, ite_false] at hrun
    have htop := Cmd.Runs.branch (r := r) (e := .skip)
      (z := Cmd.pop r ;; Cmd.branch r .skip
        (Cmd.pop r ;; Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (Cmd.push r false ;; ifNonzero))
      (o := ifNonzero) (σ := σ) (T := T) (τ := τ) (by
        rw [hr, hbits]; dsimp [Cmd.select]; exact hrun)
    exact htop.mono (by omega)
  · simp only [hz, ite_false] at hrun
    have hrest : Function.update (Function.update σ r (true :: l)) r (false :: true :: l) = σ := by
      simp [Function.update_idem, hr, hbits]
    have hpop1 : Cmd.Runs (Cmd.pop r) σ 1 (Function.update σ r (true :: l)) := by
      simpa [hr, hbits] using (Cmd.Runs.pop (r := r) (σ := σ))
    have hpush1 : Cmd.Runs (Cmd.push r false) (Function.update σ r (true :: l)) 1 σ := by
      have h := Cmd.Runs.push (r := r) (a := false) (σ := Function.update σ r (true :: l))
      simp only [Function.update_self] at h
      exact h.congr hrest
    have hmid := Cmd.Runs.branch (r := r) (e := .skip)
      (z := Cmd.pop r ;; Cmd.branch r
        (Cmd.push r false ;; Cmd.push r false ;; ifZero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
      (o := Cmd.push r false ;; ifNonzero)
      (σ := Function.update σ r (true :: l)) (T := 1 + T) (τ := τ) (by
        simp only [Function.update_self, Cmd.select]
        exact hpush1.seq hrun)
    have htop := Cmd.Runs.branch (r := r) (e := .skip)
      (z := Cmd.pop r ;; Cmd.branch r .skip
        (Cmd.pop r ;; Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (Cmd.push r false ;; ifNonzero))
      (o := ifNonzero) (σ := σ) (T := 1 + (1 + T + 1)) (τ := τ) (by
        rw [hr, hbits]; dsimp [Cmd.select]
        exact hpop1.seq hmid)
    exact htop.mono (by omega)
  · simp only [hz, ite_false] at hrun
    have hrest : Function.update (Function.update (Function.update (Function.update σ r (false :: b :: l)) r (b :: l)) r (false :: b :: l)) r (false :: false :: b :: l) = σ := by
      simp [Function.update_idem, hr, hbits]
    have hpop1 : Cmd.Runs (Cmd.pop r) σ 1 (Function.update σ r (false :: b :: l)) := by
      simpa [hr, hbits] using (Cmd.Runs.pop (r := r) (σ := σ))
    have hpop2 : Cmd.Runs (Cmd.pop r) (Function.update σ r (false :: b :: l)) 1
        (Function.update (Function.update σ r (false :: b :: l)) r (b :: l)) := by
      simpa using (Cmd.Runs.pop (r := r) (σ := Function.update σ r (false :: b :: l)))
    have hpush1 : Cmd.Runs (Cmd.push r false)
        (Function.update (Function.update σ r (false :: b :: l)) r (b :: l)) 1
        (Function.update (Function.update (Function.update σ r (false :: b :: l)) r (b :: l)) r (false :: b :: l)) := by
      simpa using (Cmd.Runs.push (r := r) (a := false)
        (σ := Function.update (Function.update σ r (false :: b :: l)) r (b :: l)))
    have hpush2 : Cmd.Runs (Cmd.push r false)
        (Function.update (Function.update (Function.update σ r (false :: b :: l)) r (b :: l)) r (false :: b :: l)) 1 σ := by
      have h := Cmd.Runs.push (r := r) (a := false)
        (σ := Function.update (Function.update (Function.update σ r (false :: b :: l)) r (b :: l)) r (false :: b :: l))
      simp only [Function.update_self] at h
      exact h.congr hrest
    have hinner := Cmd.Runs.branch (r := r)
      (e := Cmd.push r false ;; Cmd.push r false ;; ifZero)
      (z := Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
      (o := Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
      (σ := Function.update (Function.update σ r (false :: b :: l)) r (b :: l))
      (T := 1 + (1 + T)) (τ := τ) (by
        cases b <;> simp only [Function.update_self, Cmd.select] <;>
          exact hpush1.seq (hpush2.seq hrun))
    have hmid := Cmd.Runs.branch (r := r) (e := .skip)
      (z := Cmd.pop r ;; Cmd.branch r
        (Cmd.push r false ;; Cmd.push r false ;; ifZero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
        (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
      (o := Cmd.push r false ;; ifNonzero)
      (σ := Function.update σ r (false :: b :: l))
      (T := 1 + (1 + (1 + T) + 1)) (τ := τ) (by
        simp only [Function.update_self, Cmd.select]
        exact hpop2.seq hinner)
    have htop := Cmd.Runs.branch (r := r) (e := .skip)
      (z := Cmd.pop r ;; Cmd.branch r .skip
        (Cmd.pop r ;; Cmd.branch r
          (Cmd.push r false ;; Cmd.push r false ;; ifZero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero)
          (Cmd.push r false ;; Cmd.push r false ;; ifNonzero))
        (Cmd.push r false ;; ifNonzero))
      (o := ifNonzero) (σ := σ) (T := 1 + (1 + (1 + (1 + T) + 1) + 1)) (τ := τ) (by
        rw [hr, hbits]; dsimp [Cmd.select]
        exact hpop1.seq hmid)
    exact htop.mono (by omega)

/-- Relocate a binary `Fraction` operation (`combineProgram`, `mulProgram`, `divideProgram`)
into the workspace `workReg s R + k`, copying inputs in and outputs back out. -/
def binaryCmd (s R : ℕ) (op : Cmd) (a b dst : Fin R) : Cmd :=
  let w := workReg s R
  Cmd.copy (numReg s a) (w + 0) (w + 4) ;;
  Cmd.copy (denReg s a) (w + 1) (w + 4) ;;
  Cmd.copy (numReg s b) (w + 2) (w + 4) ;;
  Cmd.copy (denReg s b) (w + 3) (w + 4) ;;
  op.rename (fun k => w + k) ;;
  copyTo (w + 0) (numReg s dst) (w + 4) ;;
  Cmd.clear (w + 0) ;;
  copyTo (w + 1) (denReg s dst) (w + 4) ;;
  Cmd.clear (w + 1)

theorem binaryCmd_runs {op : Cmd} {a c dst : Fin R} {b : RHS s} {reg : Fin R → Fraction}
    {z : Fraction} {T : ℕ}
    (hop : Cmd.Runs op (Fraction.pairInput (reg a, reg c)) T z.store) :
    Cmd.Runs (binaryCmd s R op a c dst) (storeOf s R b reg)
      (9 * (reg a).bits + 9 * (reg c).bits + 8 + T +
        2 * (reg dst).bits + 22 * z.bits + 8)
      (storeOf s R b (Function.update reg dst z)) := by
  let w := workReg s R
  have hw_inj : Function.Injective (fun k => w + k) := fun x y h => Nat.add_left_cancel h
  have hlt_n (i : Fin R) : numReg s i < w := by dsimp [w]; unfold numReg workReg; omega
  have hlt_d (i : Fin R) : denReg s i < w := by dsimp [w]; unfold denReg workReg; omega
  -- Step 1..4: copy inputs into w+0..w+3
  let σ0 := storeOf s R b reg
  have h0_w (k : ℕ) : σ0 (w + k) = [] := storeOf_work b reg (by dsimp [w]; omega)
  have hc0 := Cmd.copy_runs (a := numReg s a) (b := w + 0) (t := w + 4)
    (by have := hlt_n a; omega) (by have := hlt_n a; omega) (by omega) σ0 (h0_w 4)
  have hσ0_w0 : σ0 (w + 0) = [] := h0_w 0
  have hσ0_na : σ0 (numReg s a) = intBits (reg a).num := storeOf_numReg b reg a
  rw [hσ0_w0, List.append_nil, hσ0_na] at hc0
  let σ1 := Function.update σ0 (w + 0) (intBits (reg a).num)
  have hc1 := Cmd.copy_runs (a := denReg s a) (b := w + 1) (t := w + 4)
    (by have := hlt_d a; omega) (by have := hlt_d a; omega) (by omega) σ1
    (by simp [σ1, h0_w 4])
  have hσ1_da : σ1 (denReg s a) = intBits (reg a).den := by
    dsimp only [σ1]; rw [Function.update_of_ne (by have := hlt_d a; omega)]; exact storeOf_denReg b reg a
  have hσ1_w1 : σ1 (w + 1) = [] := by
    dsimp only [σ1]; rw [Function.update_of_ne (by omega)]; exact h0_w 1
  rw [hσ1_w1, List.append_nil, hσ1_da] at hc1
  let σ2 := Function.update σ1 (w + 1) (intBits (reg a).den)
  have hc2 := Cmd.copy_runs (a := numReg s c) (b := w + 2) (t := w + 4)
    (by have := hlt_n c; omega) (by have := hlt_n c; omega) (by omega) σ2
    (by dsimp only [σ2, σ1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h0_w 4)
  have hσ2_nc : σ2 (numReg s c) = intBits (reg c).num := by
    dsimp only [σ2, σ1]
    rw [Function.update_of_ne (by have := hlt_n c; omega),
      Function.update_of_ne (by have := hlt_n c; omega)]
    exact storeOf_numReg b reg c
  have hσ2_w2 : σ2 (w + 2) = [] := by
    dsimp only [σ2, σ1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h0_w 2
  rw [hσ2_w2, List.append_nil, hσ2_nc] at hc2
  let σ3 := Function.update σ2 (w + 2) (intBits (reg c).num)
  have hc3 := Cmd.copy_runs (a := denReg s c) (b := w + 3) (t := w + 4)
    (by have := hlt_d c; omega) (by have := hlt_d c; omega) (by omega) σ3
    (by dsimp only [σ3, σ2, σ1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h0_w 4)
  have hσ3_dc : σ3 (denReg s c) = intBits (reg c).den := by
    dsimp only [σ3, σ2, σ1]
    rw [Function.update_of_ne (by have := hlt_d c; omega),
      Function.update_of_ne (by have := hlt_d c; omega),
      Function.update_of_ne (by have := hlt_d c; omega)]
    exact storeOf_denReg b reg c
  have hσ3_w3 : σ3 (w + 3) = [] := by
    dsimp only [σ3, σ2, σ1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h0_w 3
  rw [hσ3_w3, List.append_nil, hσ3_dc] at hc3
  let σ4 := Function.update σ3 (w + 3) (intBits (reg c).den)
  -- Identify σ4 = graft (w + ·) (pairInput (reg a, reg c)) σ0
  have hσ4_eq : σ4 = Cmd.graft (fun k => w + k) (Fraction.pairInput (reg a, reg c)) σ0 := by
    funext r
    by_cases hr : w ≤ r
    · obtain ⟨k, rfl⟩ : ∃ k, r = w + k := ⟨r - w, by omega⟩
      rw [Cmd.graft_apply hw_inj]
      rcases k with _ | _ | _ | _ | k
      · dsimp only [σ4, σ3, σ2, σ1, Fraction.pairInput]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]; rfl
      · dsimp only [σ4, σ3, σ2, σ1, Fraction.pairInput]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]; rfl
      · dsimp only [σ4, σ3, σ2, σ1, Fraction.pairInput]
        rw [Function.update_of_ne (by omega), Function.update_self]; rfl
      · dsimp only [σ4, σ3, σ2, σ1, Fraction.pairInput]
        rw [Function.update_self]; rfl
      · dsimp only [σ4, σ3, σ2, σ1, Fraction.pairInput]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0_w (k + 4)]
        simp [Fraction.store, pairStore]
    · have hnot : ¬ ∃ k, w + k = r := by rintro ⟨k, hk⟩; omega
      unfold Cmd.graft
      rw [Function.extend_apply' _ _ _ hnot]
      dsimp only [σ4, σ3, σ2, σ1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  -- Step 5: run op.rename (w + ·)
  have hren := hop.rename hw_inj σ0
  rw [← hσ4_eq] at hren
  let σ5 := Cmd.graft (fun k => w + k) z.store σ0
  have hσ5_w0 : σ5 (w + 0) = intBits z.num := by
    dsimp only [σ5]; rw [Cmd.graft_apply hw_inj]; simp [Fraction.store, pairStore]
  have hσ5_w1 : σ5 (w + 1) = intBits z.den := by
    dsimp only [σ5]; rw [Cmd.graft_apply hw_inj]; simp [Fraction.store, pairStore]
  have hσ5_w4 : σ5 (w + 4) = [] := by
    dsimp only [σ5]; rw [Cmd.graft_apply hw_inj]; simp [Fraction.store, pairStore]
  have hσ5_lt {r : ℕ} (hr : r < w) : σ5 r = σ0 r := by
    have hnot : ¬ ∃ k, w + k = r := by rintro ⟨k, hk⟩; omega
    dsimp only [σ5]; unfold Cmd.graft; rw [Function.extend_apply' _ _ _ hnot]
  -- Step 6: copyTo (w + 0) (numReg s dst) (w + 4)
  have ho0 := copyTo_runs (src := w + 0) (dst := numReg s dst) (tmp := w + 4)
    (by omega) (by have := hlt_n dst; omega) σ5 hσ5_w4
  have hσ0_nd : σ0 (numReg s dst) = intBits (reg dst).num := storeOf_numReg b reg dst
  rw [hσ5_w0, hσ5_lt (hlt_n dst), hσ0_nd] at ho0
  let σ6 := Function.update σ5 (numReg s dst) (intBits z.num)
  -- Step 7: clear (w + 0)
  have hcl0 := Cmd.clear_runs (w + 0) σ6
  have hσ6_w0 : σ6 (w + 0) = intBits z.num := by
    dsimp only [σ6]; rw [Function.update_of_ne (by have := hlt_n dst; omega)]; exact hσ5_w0
  rw [hσ6_w0] at hcl0
  let σ7 := Function.update σ6 (w + 0) []
  -- Step 8: copyTo (w + 1) (denReg s dst) (w + 4)
  have ho1 := copyTo_runs (src := w + 1) (dst := denReg s dst) (tmp := w + 4)
    (by omega) (by have := hlt_d dst; omega) σ7
    (by dsimp only [σ7, σ6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by have := hlt_n dst; omega)]; exact hσ5_w4)
  have hσ7_w1 : σ7 (w + 1) = intBits z.den := by
    dsimp only [σ7, σ6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by have := hlt_n dst; omega)]; exact hσ5_w1
  have hσ7_dd : σ7 (denReg s dst) = intBits (reg dst).den := by
    have hne1 : denReg s dst ≠ w + 0 := by have := hlt_d dst; omega
    have hne2 : denReg s dst ≠ numReg s dst := by unfold denReg numReg; omega
    dsimp only [σ7, σ6]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hσ5_lt (hlt_d dst)]
    exact storeOf_denReg b reg dst
  rw [hσ7_w1, hσ7_dd] at ho1
  let σ8 := Function.update σ7 (denReg s dst) (intBits z.den)
  -- Step 9: clear (w + 1)
  have hcl1 := Cmd.clear_runs (w + 1) σ8
  have hσ8_w1 : σ8 (w + 1) = intBits z.den := by
    dsimp only [σ8]; rw [Function.update_of_ne (by have := hlt_d dst; omega)]; exact hσ7_w1
  rw [hσ8_w1] at hcl1
  let σ9 := Function.update σ8 (w + 1) []
  -- Combine all 9 steps
  have hfinal : σ9 = storeOf s R b (Function.update reg dst z) := by
    rw [← storeOf_update]
    funext r
    by_cases hr : w ≤ r
    · obtain ⟨k, rfl⟩ : ∃ k, r = w + k := ⟨r - w, by omega⟩
      have hne_n : w + k ≠ numReg s dst := by have := hlt_n dst; omega
      have hne_d : w + k ≠ denReg s dst := by have := hlt_d dst; omega
      rw [Function.update_of_ne hne_d, Function.update_of_ne hne_n, storeOf_work b reg (by dsimp [w]; omega)]
      rcases k with _ | _ | k
      · dsimp only [σ9, σ8, σ7]
        rw [Function.update_of_ne (by omega), Function.update_of_ne hne_d, Function.update_self]
      · dsimp only [σ9]; rw [Function.update_self]
      · dsimp only [σ9, σ8, σ7, σ6, σ5]
        rw [Function.update_of_ne (by omega), Function.update_of_ne hne_d,
          Function.update_of_ne (by omega), Function.update_of_ne hne_n,
          Cmd.graft_apply hw_inj]
        simp [Fraction.store, pairStore]
    · have hlt : r < w := by omega
      dsimp only [σ9, σ8, σ7, σ6]
      rw [Function.update_of_ne (by omega)]
      by_cases hd : r = denReg s dst
      · subst hd; simp
      · rw [Function.update_of_ne hd, Function.update_of_ne hd, Function.update_of_ne (by omega)]
        by_cases hn : r = numReg s dst
        · subst hn; simp
        · rw [Function.update_of_ne hn, Function.update_of_ne hn, hσ5_lt hlt]
  have hall := hc0.seq (hc1.seq (hc2.seq (hc3.seq (hren.seq (ho0.seq (hcl0.seq (ho1.seq hcl1)))))))
  refine (hall.congr hfinal).mono ?_
  simp only [Fraction.bits]
  omega

/-- Compile a `RatProg` to a concrete `Cmd`. -/
def compile : RatProg s R → Cmd
  | .skip => .skip
  | .seq p q => compile p ;; compile q
  | .loadConst dst q =>
      writeConst (numReg s dst) (intBits q.num) ;;
      writeConst (denReg s dst) (intBits q.den)
  | .loadInput dst idx =>
      copyTo (idx.val + 1) (numReg s dst) (workReg s R) ;;
      writeConst (denReg s dst) (intBits 1)
  | .copy src dst =>
      copyTo (numReg s src) (numReg s dst) (workReg s R) ;;
      copyTo (denReg s src) (denReg s dst) (workReg s R)
  | .loadNum src dst =>
      copyTo (numReg s src) (numReg s dst) (workReg s R) ;;
      writeConst (denReg s dst) (intBits 1)
  | .loadDen src dst =>
      copyTo (denReg s src) (numReg s dst) (workReg s R) ;;
      writeConst (denReg s dst) (intBits 1)
  | .add a b dst => binaryCmd s R (Fraction.combineProgram false) a b dst
  | .sub a b dst => binaryCmd s R (Fraction.combineProgram true) a b dst
  | .mul a b dst => binaryCmd s R Fraction.mulProgram a b dst
  | .div a b dst => binaryCmd s R Fraction.divideProgram a b dst
  | .branchZero r z nz => zeroBranchCmd (numReg s r) (compile z) (compile nz)

/-- Helper: scale a `PolySoft` bound by a nonnegative constant `c`. -/
private theorem polySoft_scale {ι : Type*} {L : ι → ℕ} {T : ι → ℝ}
    (h : PolySoft L (fun _ => 1) T) (c : ℝ) (hc : 0 ≤ c) :
    PolySoft L (fun _ => 1) (fun i => c * T i) :=
  h.mul_poly (K := fun _ => c) c 0 (fun _ => ⟨hc, by simp⟩)

/-- Helper: lift a `Division.Fraction` binary program `Affordable` theorem to `binaryCmd`. -/
private theorem binaryCmd_affordable {ι : Type*} {L : ι → ℕ}
    {b : ι → RHS s} {reg : ι → Fin R → Fraction}
    {op : Cmd} {a c dst : Fin R} {f : Fraction → Fraction → Fraction}
    (hbits : PolySoft L (fun _ => 1) (fun i => (maxBits (reg i) : ℝ)))
    (hop : ∃ B : Budget, ∀ i, ∃ T : ℕ,
      (T : ℝ) ≤ B.soft (Fraction.pairLength (reg i a, reg i c)) ∧
      Cmd.Runs op (Fraction.pairInput (reg i a, reg i c)) T (f (reg i a) (reg i c)).store)
    (hf_bits : ∀ i, (f (reg i a) (reg i c)).bits ≤ 4 * maxBits (reg i)) :
    Cmd.Affordable (binaryCmd s R op a c dst) L (fun _ => 1)
      (fun i => storeOf s R (b i) (reg i))
      (fun i => storeOf s R (b i) (Function.update (reg i) dst (f (reg i a) (reg i c)))) := by
  have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
  obtain ⟨B, hB⟩ := hop
  choose T hTB hTruns using hB
  refine Cmd.affordable_iff.mpr ⟨fun i =>
    9 * (reg i a).bits + 9 * (reg i c).bits + 8 + T i +
      2 * (reg i dst).bits + 22 * (f (reg i a) (reg i c)).bits + 8, ?_, fun i =>
    binaryCmd_runs (hTruns i)⟩
  -- Bound pairLength by 2 * maxBits
  have hpair : PolySoft L (fun _ => 1) (fun i => (Fraction.pairLength (reg i a, reg i c) : ℝ)) := by
    have h2 := polySoft_scale hbits 2 (by norm_num)
    refine h2.of_le fun i => ?_
    have ha := bits_le_maxBits (reg i) a
    have hc := bits_le_maxBits (reg i) c
    have : Fraction.pairLength (reg i a, reg i c) ≤ 2 * maxBits (reg i) := by
      dsimp only [Fraction.pairLength]; omega
    exact_mod_cast this
  have hT_ps : PolySoft L (fun _ => 1) (fun i => (T i : ℝ)) :=
    (PolySoft.soft_comp hv hpair B).of_le hTB
  have hlin : PolySoft L (fun _ => 1) (fun i => (108 : ℝ) * (maxBits (reg i) : ℝ) + 16) :=
    (polySoft_scale hbits 108 (by norm_num)).add hv (PolySoft.const hv 16)
  refine (hlin.add hv hT_ps).of_le fun i => ?_
  have ha := bits_le_maxBits (reg i) a
  have hc := bits_le_maxBits (reg i) c
  have hd := bits_le_maxBits (reg i) dst
  have hf := hf_bits i
  have hnat : 9 * (reg i a).bits + 9 * (reg i c).bits + 8 +
      2 * (reg i dst).bits + 22 * (f (reg i a) (reg i c)).bits + 8 ≤
      108 * maxBits (reg i) + 16 := by omega
  have hreal : ((9 * (reg i a).bits + 9 * (reg i c).bits + 8 +
      2 * (reg i dst).bits + 22 * (f (reg i a) (reg i c)).bits + 8 : ℕ) : ℝ) ≤
      108 * (maxBits (reg i) : ℝ) + 16 := by exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

/-- Helper: extract a single `Budget` from `Cmd.Affordable` with `v = 1` when `L ≥ 1`. -/
private theorem affordable_to_soft_budget {ι : Type*} {c : Cmd} {L : ι → ℕ}
    {σ τ : ι → Cmd.Store} (h : Cmd.Affordable c L (fun _ => 1) σ τ) (hL : ∀ i, 1 ≤ L i) :
    ∃ B : Budget, ∀ i, ∃ T : ℕ, (T : ℝ) ≤ B.soft (L i) ∧ Cmd.Runs c (σ i) T (τ i) := by
  obtain ⟨T, hT, hruns⟩ := Cmd.affordable_iff.mp h
  obtain ⟨B, hB⟩ := hT.to_soft hL
  exact ⟨B, fun i => ⟨T i, hB i, hruns i⟩⟩

/-- **Compilation metatheorem.** Any safe `RatProg` compiles to a single `Cmd` that is
`Cmd.Affordable` with respect to `L` (`v = 1`), provided initial register bit lengths and input
lengths are `PolySoft L (fun _ => 1)`. -/
theorem compile_affordable {ι : Type*} (p : RatProg s R)
    (L : ι → ℕ) (b : ι → RHS s) (reg : ι → Fin R → Fraction)
    (hL_in : PolySoft L (fun _ => 1) (fun i => (inputLength (b i) : ℝ)))
    (hbits : PolySoft L (fun _ => 1) (fun i => (maxBits (reg i) : ℝ)))
    (hsafe : ∀ i, Safe p (b i) (reg i)) :
    Cmd.Affordable (compile p) L (fun _ => 1)
      (fun i => storeOf s R (b i) (reg i))
      (fun i => storeOf s R (b i) (eval p (b i) (reg i))) := by
  induction p generalizing ι with
  | skip =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    refine Cmd.affordable_iff.mpr ⟨fun _ => 0, by simpa using PolySoft.const (L := L) hv 0,
      fun i => Cmd.Runs.skip⟩
  | seq p q ihp ihq =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    have hp_safe : ∀ i, Safe p (b i) (reg i) := fun i => (hsafe i).1
    have hq_safe : ∀ i, Safe q (b i) (eval p (b i) (reg i)) := fun i => (hsafe i).2
    have h1 := ihp L b reg hL_in hbits hp_safe
    have hbits' : PolySoft L (fun _ => 1) (fun i => (maxBits (eval p (b i) (reg i)) : ℝ)) := by
      have hsum := hbits.add hv hL_in
      have hmul := polySoft_scale hsum (bitScale p : ℝ) (by positivity)
      have htot := hmul.add hv (PolySoft.const hv (bitOffset p : ℝ))
      refine htot.of_le fun i => ?_
      have := maxBits_eval p (b i) (reg i)
      exact_mod_cast this
    have h2 := ihq L b (fun i => eval p (b i) (reg i)) hL_in hbits' hq_safe
    exact h1.seq hv h2
  | loadConst dst q =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    refine Cmd.affordable_iff.mpr ⟨fun i =>
      2 * (intBits (reg i dst).num).length + 1 + (intBits q.num).length +
      (2 * (intBits (reg i dst).den).length + 1 + (intBits q.den).length), ?_, fun i => ?_⟩
    · have hlin := (polySoft_scale hbits 2 (by norm_num)).add hv
        (PolySoft.const hv (q.bits + 2 : ℝ))
      refine hlin.of_le fun i => ?_
      have hd := bits_le_maxBits (reg i) dst
      simp only [Fraction.bits] at hd ⊢
      have hnat : 2 * (intBits (reg i dst).num).length + 1 + (intBits q.num).length +
          (2 * (intBits (reg i dst).den).length + 1 + (intBits q.den).length) ≤
          2 * maxBits (reg i) + (q.bits + 2) := by
        simp only [Fraction.bits]; omega
      exact_mod_cast hnat
    · have h1 := writeConst_runs (numReg s dst) (intBits q.num) (storeOf s R (b i) (reg i))
      rw [storeOf_numReg] at h1
      have h2 := writeConst_runs (denReg s dst) (intBits q.den)
        (Function.update (storeOf s R (b i) (reg i)) (numReg s dst) (intBits q.num))
      rw [Function.update_of_ne (by unfold denReg numReg; omega), storeOf_denReg] at h2
      exact (h1.seq h2).congr (storeOf_update (b i) (reg i) dst q)
  | loadInput dst idx =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    refine Cmd.affordable_iff.mpr ⟨fun i =>
      (2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (b i idx)).length + 2)) +
      (2 * (intBits (reg i dst).den).length + 1 + (intBits 1).length), ?_, fun i => ?_⟩
    · have hlin := ((polySoft_scale hbits 2 (by norm_num)).add hv
        (polySoft_scale hL_in 9 (by norm_num))).add hv (PolySoft.const hv 6)
      refine hlin.of_le fun i => ?_
      have hd := bits_le_maxBits (reg i) dst
      have hi := intBits_len_le_inputLength (b i) idx
      have h1len : (intBits 1).length = 2 := by simp [length_intBits]
      simp only [Fraction.bits] at hd
      have hnat : 2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (b i idx)).length + 2) +
          (2 * (intBits (reg i dst).den).length + 1 + (intBits 1).length) ≤
          2 * maxBits (reg i) + 9 * inputLength (b i) + 6 := by omega
      exact_mod_cast hnat
    · have h1 := copyTo_runs (src := idx.val + 1) (dst := numReg s dst) (tmp := workReg s R)
        (by unfold workReg; omega) (by unfold numReg workReg; omega)
        (storeOf s R (b i) (reg i)) (storeOf_work (b i) (reg i) le_rfl)
      rw [storeOf_input, storeOf_numReg] at h1
      have h2 := writeConst_runs (denReg s dst) (intBits 1)
        (Function.update (storeOf s R (b i) (reg i)) (numReg s dst) (intBits (b i idx)))
      rw [Function.update_of_ne (by unfold denReg numReg; omega), storeOf_denReg] at h2
      exact (h1.seq h2).congr (storeOf_update (b i) (reg i) dst (fracOfInt (b i idx)))
  | copy src dst =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    refine Cmd.affordable_iff.mpr ⟨fun i =>
      (2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (reg i src).num).length + 2)) +
      (2 * (intBits (reg i dst).den).length + 1 + (9 * (intBits (reg i src).den).length + 2)),
      ?_, fun i => ?_⟩
    · have hlin := (polySoft_scale hbits 11 (by norm_num)).add hv
        (PolySoft.const hv 6)
      refine hlin.of_le fun i => ?_
      have hd := bits_le_maxBits (reg i) dst
      have hs := bits_le_maxBits (reg i) src
      simp only [Fraction.bits] at hd hs
      have hnat : 2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (reg i src).num).length + 2) +
          (2 * (intBits (reg i dst).den).length + 1 + (9 * (intBits (reg i src).den).length + 2)) ≤
          11 * maxBits (reg i) + 6 := by omega
      exact_mod_cast hnat
    · have h1 := copyTo_runs (src := numReg s src) (dst := numReg s dst) (tmp := workReg s R)
        (by unfold numReg workReg; omega) (by unfold numReg workReg; omega)
        (storeOf s R (b i) (reg i)) (storeOf_work (b i) (reg i) le_rfl)
      rw [storeOf_numReg, storeOf_numReg] at h1
      have h2 := copyTo_runs (src := denReg s src) (dst := denReg s dst) (tmp := workReg s R)
        (by unfold denReg workReg; omega) (by unfold denReg workReg; omega)
        (Function.update (storeOf s R (b i) (reg i)) (numReg s dst) (intBits (reg i src).num))
        (by rw [Function.update_of_ne (by unfold numReg workReg; omega)]; exact storeOf_work _ _ le_rfl)
      rw [Function.update_of_ne (by unfold denReg numReg; omega),
        Function.update_of_ne (by unfold denReg numReg; omega),
        storeOf_denReg, storeOf_denReg] at h2
      exact (h1.seq h2).congr (storeOf_update (b i) (reg i) dst (reg i src))
  | loadNum src dst =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    refine Cmd.affordable_iff.mpr ⟨fun i =>
      (2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (reg i src).num).length + 2)) +
      (2 * (intBits (reg i dst).den).length + 1 + (intBits 1).length), ?_, fun i => ?_⟩
    · have hlin := (polySoft_scale hbits 11 (by norm_num)).add hv
        (PolySoft.const hv 6)
      refine hlin.of_le fun i => ?_
      have hd := bits_le_maxBits (reg i) dst
      have hs := bits_le_maxBits (reg i) src
      have h1len : (intBits 1).length = 2 := by simp [length_intBits]
      simp only [Fraction.bits] at hd hs
      have hnat : 2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (reg i src).num).length + 2) +
          (2 * (intBits (reg i dst).den).length + 1 + (intBits 1).length) ≤
          11 * maxBits (reg i) + 6 := by omega
      exact_mod_cast hnat
    · have h1 := copyTo_runs (src := numReg s src) (dst := numReg s dst) (tmp := workReg s R)
        (by unfold numReg workReg; omega) (by unfold numReg workReg; omega)
        (storeOf s R (b i) (reg i)) (storeOf_work (b i) (reg i) le_rfl)
      rw [storeOf_numReg, storeOf_numReg] at h1
      have h2 := writeConst_runs (denReg s dst) (intBits 1)
        (Function.update (storeOf s R (b i) (reg i)) (numReg s dst) (intBits (reg i src).num))
      rw [Function.update_of_ne (by unfold denReg numReg; omega), storeOf_denReg] at h2
      exact (h1.seq h2).congr (storeOf_update (b i) (reg i) dst (fracOfInt (reg i src).num))
  | loadDen src dst =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    refine Cmd.affordable_iff.mpr ⟨fun i =>
      (2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (reg i src).den).length + 2)) +
      (2 * (intBits (reg i dst).den).length + 1 + (intBits 1).length), ?_, fun i => ?_⟩
    · have hlin := (polySoft_scale hbits 11 (by norm_num)).add hv
        (PolySoft.const hv 6)
      refine hlin.of_le fun i => ?_
      have hd := bits_le_maxBits (reg i) dst
      have hs := bits_le_maxBits (reg i) src
      have h1len : (intBits 1).length = 2 := by simp [length_intBits]
      simp only [Fraction.bits] at hd hs
      have hnat : 2 * (intBits (reg i dst).num).length + 1 + (9 * (intBits (reg i src).den).length + 2) +
          (2 * (intBits (reg i dst).den).length + 1 + (intBits 1).length) ≤
          11 * maxBits (reg i) + 6 := by omega
      exact_mod_cast hnat
    · have h1 := copyTo_runs (src := denReg s src) (dst := numReg s dst) (tmp := workReg s R)
        (by unfold denReg workReg; omega) (by unfold numReg workReg; omega)
        (storeOf s R (b i) (reg i)) (storeOf_work (b i) (reg i) le_rfl)
      rw [storeOf_denReg, storeOf_numReg] at h1
      have h2 := writeConst_runs (denReg s dst) (intBits 1)
        (Function.update (storeOf s R (b i) (reg i)) (numReg s dst) (intBits (reg i src).den))
      rw [Function.update_of_ne (by unfold denReg numReg; omega), storeOf_denReg] at h2
      exact (h1.seq h2).congr (storeOf_update (b i) (reg i) dst (fracOfInt (reg i src).den))
  | add a c dst =>
    have hsoft := affordable_to_soft_budget (Fraction.combineProgram_affordable false) (fun p => by
      simp only [Fraction.pairLength, Fraction.bits, length_intBits]; omega)
    obtain ⟨B, hB⟩ := hsoft
    exact binaryCmd_affordable (f := Fraction.add) hbits
      ⟨B, fun i => by simpa using hB (reg i a, reg i c)⟩
      (fun i => by
        have := (Fraction.arithmetic_bits (reg i a) (reg i c)).1
        have ha := bits_le_maxBits (reg i) a; have hc := bits_le_maxBits (reg i) c; omega)
  | sub a c dst =>
    have hsoft := affordable_to_soft_budget (Fraction.combineProgram_affordable true) (fun p => by
      simp only [Fraction.pairLength, Fraction.bits, length_intBits]; omega)
    obtain ⟨B, hB⟩ := hsoft
    exact binaryCmd_affordable (f := Fraction.sub) hbits
      ⟨B, fun i => by simpa using hB (reg i a, reg i c)⟩
      (fun i => by
        have := (Fraction.arithmetic_bits (reg i a) (reg i c)).2.1
        have ha := bits_le_maxBits (reg i) a; have hc := bits_le_maxBits (reg i) c; omega)
  | mul a c dst =>
    have hsoft := affordable_to_soft_budget Fraction.mulProgram_affordable (fun p => by
      simp only [Fraction.pairLength, Fraction.bits, length_intBits]; omega)
    obtain ⟨B, hB⟩ := hsoft
    exact binaryCmd_affordable (f := Fraction.mul) hbits
      ⟨B, fun i => hB (reg i a, reg i c)⟩
      (fun i => by
        have := (Fraction.arithmetic_bits (reg i a) (reg i c)).2.2.1
        have ha := bits_le_maxBits (reg i) a; have hc := bits_le_maxBits (reg i) c; omega)
  | div a c dst =>
    have hsoft := affordable_to_soft_budget Fraction.divideProgram_affordable (fun p => by
      simp only [Fraction.pairLength, Fraction.bits, length_intBits]; omega)
    obtain ⟨B, hB⟩ := hsoft
    refine binaryCmd_affordable (f := safeDiv) hbits ⟨B, fun i => ?_⟩
      (fun i => by
        have := safeDiv_bits (reg i a) (reg i c)
        have ha := bits_le_maxBits (reg i) a; have hc := bits_le_maxBits (reg i) c; omega)
    have hne : (reg i c).num ≠ 0 := hsafe i
    obtain ⟨T, hT, hr⟩ := hB ⟨(reg i a, reg i c), hne⟩
    exact ⟨T, hT, by simpa [safeDiv_eq hne] using hr⟩
  | branchZero r z nz ihz ihnz =>
    have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
    let ι0 := {i : ι // (reg i r).num = 0}
    let ι1 := {i : ι // (reg i r).num ≠ 0}
    have hz := ihz (fun i : ι0 => L i.1) (fun i => b i.1) (fun i => reg i.1)
      (hL_in.reindex Subtype.val) (hbits.reindex Subtype.val)
      (fun i => by simpa [Safe, i.2] using hsafe i.1)
    have hnz := ihnz (fun i : ι1 => L i.1) (fun i => b i.1) (fun i => reg i.1)
      (hL_in.reindex Subtype.val) (hbits.reindex Subtype.val)
      (fun i => by simpa [Safe, i.2] using hsafe i.1)
    refine Cmd.Affordable.cases hv (fun i => (reg i r).num = 0) ?_ ?_
    · obtain ⟨T, hT, hruns⟩ := Cmd.affordable_iff.mp hz
      refine Cmd.affordable_iff.mpr ⟨fun i => T i + 7, ?_, fun i => ?_⟩
      · simpa using hT.add (fun _ => le_rfl) (PolySoft.const (fun _ => le_rfl) 7)
      · have hrun : Cmd.Runs (if (reg i.1 r).num = 0 then compile z else compile nz)
            (storeOf s R (b i.1) (reg i.1)) (T i)
            (storeOf s R (b i.1) (eval (.branchZero r z nz) (b i.1) (reg i.1))) := by
          simpa [eval, i.2] using hruns i
        exact zeroBranchCmd_runs (storeOf_numReg (b i.1) (reg i.1) r) hrun
    · obtain ⟨T, hT, hruns⟩ := Cmd.affordable_iff.mp hnz
      refine Cmd.affordable_iff.mpr ⟨fun i => T i + 7, ?_, fun i => ?_⟩
      · simpa using hT.add (fun _ => le_rfl) (PolySoft.const (fun _ => le_rfl) 7)
      · have hrun : Cmd.Runs (if (reg i.1 r).num = 0 then compile z else compile nz)
            (storeOf s R (b i.1) (reg i.1)) (T i)
            (storeOf s R (b i.1) (eval (.branchZero r z nz) (b i.1) (reg i.1))) := by
          simpa [eval, i.2] using hruns i
        exact zeroBranchCmd_runs (storeOf_numReg (b i.1) (reg i.1) r) hrun

/-- Full machine program for a `RatProg`: initialize all registers to `0/1` and execute `compile p`. -/
def fullCmd (p : RatProg s R) : Cmd :=
  initRegs s R ;; compile p

/-- Running `fullCmd p` from `load b` takes `soft(inputLength b)` steps for one uniform `Budget`,
provided `1 ≤ inputLength b` (always true for `Model` since `2 ≤ inputLength b`) and `Safe`. -/
theorem fullCmd_soft {P : RHS s → Prop} (p : RatProg s R)
    (hL : ∀ b, P b → 1 ≤ inputLength b)
    (hsafe : ∀ b, P b → Safe p b (fun _ => fracZero)) :
    ∃ B : Budget, ∀ b, P b → ∃ T : ℕ, (T : ℝ) ≤ B.soft (inputLength b) ∧
      Cmd.Runs (fullCmd p) (load b) T
        (storeOf s R b (eval p b (fun _ => fracZero))) := by
  let ι := {b : RHS s // P b}
  have hv : ∀ _ : ι, 1 ≤ (1 : ℕ) := fun _ => le_rfl
  have hinit : Cmd.Affordable (initRegs s R) (fun i : ι => inputLength i.1) (fun _ => 1)
      (fun i => load i.1) (fun i => storeOf s R i.1 (fun _ => fracZero)) :=
    Cmd.affordable_iff.mpr ⟨fun _ => 4 * R, PolySoft.const hv _, fun i => initRegs_runs s R i.1⟩
  have hL_in : PolySoft (fun i : ι => inputLength i.1) (fun _ => 1)
      (fun i => (inputLength i.1 : ℝ)) :=
    PolySoft.size.of_le fun i => by push_cast; linarith
  have hbits0 : PolySoft (fun i : ι => inputLength i.1) (fun _ => 1)
      (fun _ => (maxBits (R := R) (fun _ => fracZero) : ℝ)) :=
    PolySoft.const hv _
  have hcomp := compile_affordable p (fun i : ι => inputLength i.1) Subtype.val
    (fun _ => fun _ => fracZero) hL_in hbits0 (fun i => hsafe i.1 i.2)
  have hboth := hinit.seq hv hcomp
  obtain ⟨B, hB⟩ := affordable_to_soft_budget hboth (fun i => hL i.1 i.2)
  exact ⟨B, fun b hb => hB ⟨b, hb⟩⟩

/-! ### Register relocation (`embed`) -/

/-- Relocate a `RatProg` from `Fin R₁` into `Fin R₂` along an injective map `f`. -/
def embed {R₁ R₂ : ℕ} (f : Fin R₁ → Fin R₂) : RatProg s R₁ → RatProg s R₂
  | .skip => .skip
  | .seq p q => .seq (embed f p) (embed f q)
  | .loadConst dst q => .loadConst (f dst) q
  | .loadInput dst idx => .loadInput (f dst) idx
  | .copy src dst => .copy (f src) (f dst)
  | .loadNum src dst => .loadNum (f src) (f dst)
  | .loadDen src dst => .loadDen (f src) (f dst)
  | .add a b dst => .add (f a) (f b) (f dst)
  | .sub a b dst => .sub (f a) (f b) (f dst)
  | .mul a b dst => .mul (f a) (f b) (f dst)
  | .div a b dst => .div (f a) (f b) (f dst)
  | .branchZero r z nz => .branchZero (f r) (embed f z) (embed f nz)

theorem eval_embed_spec {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    (p : RatProg s R₁) (b : RHS s) (reg : Fin R₂ → Fraction) :
    (∀ r, eval (embed f p) b reg (f r) = eval p b (reg ∘ f) r) ∧
    (∀ r', (∀ r, f r ≠ r') → eval (embed f p) b reg r' = reg r') ∧
    (Safe (embed f p) b reg ↔ Safe p b (reg ∘ f)) := by
  induction p generalizing reg with
  | skip => simp [embed, eval, Safe]
  | seq p q ihp ihq =>
    obtain ⟨hp1, hp2, hp3⟩ := ihp reg
    have hcomp : eval (embed f p) b reg ∘ f = eval p b (reg ∘ f) := funext hp1
    obtain ⟨hq1, hq2, hq3⟩ := ihq (eval (embed f p) b reg)
    rw [hcomp] at hq1 hq3
    refine ⟨hq1, fun r' hr' => ?_, ?_⟩
    · simp only [embed, eval]
      rw [hq2 r' hr', hp2 r' hr']
    · simp only [embed, Safe]
      exact ⟨fun h => ⟨hp3.mp h.1, hq3.mp h.2⟩, fun h => ⟨hp3.mpr h.1, hq3.mpr h.2⟩⟩
  | loadConst dst q =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | loadInput dst idx =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | copy src dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | loadNum src dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | loadDen src dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | add a c dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | sub a c dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | mul a c dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | div a c dst =>
    refine ⟨fun r => ?_, fun r' hr' => ?_, Iff.rfl⟩
    · simp only [embed, eval]
      by_cases h : r = dst
      · subst h; simp
      · rw [Function.update_of_ne (hf.ne h), Function.update_of_ne h]; rfl
    · simp only [embed, eval]
      rw [Function.update_of_ne (Ne.symm (hr' dst))]
  | branchZero r z nz ihz ihnz =>
    simp only [embed, eval, Safe, Function.comp_apply]
    split_ifs
    · exact ihz reg
    · exact ihnz reg

/-- Uniform linear bound including initialization, for nonempty inputs. -/
theorem output_bits_linear (p : RatProg s R) :
    ∃ C : ℕ, ∀ b : RHS s, 1 ≤ inputLength b → ∀ i : Fin R,
      (eval p b (fun _ => fracZero) i).bits ≤ C * inputLength b := by
  let K := bitScale p * maxBits (R := R) (fun _ => fracZero) + bitOffset p
  refine ⟨K + bitScale p, fun b hb i => ?_⟩
  apply (bits_le_maxBits _ i).trans
  apply (maxBits_eval p b _).trans
  have hk : K ≤ K * inputLength b := Nat.le_mul_of_pos_right K hb
  rw [Nat.add_mul, Nat.mul_add]
  unfold K at *
  omega

end RatProg

/-! ## Section 2: Compiling Buchberger elimination (`Eliminate.lean`) into `RatProg` -/

namespace ElimProg

noncomputable section

open Classical MvPolynomial MonomialOrder Eliminate

variable {s n : ℕ}

/-- Total rational registers used by the Buchberger elimination compiler. -/
def nRegs (U : Finset (Fin (n + 1) →₀ ℕ)) (L D : ℕ) : ℕ :=
  (L + 3) * U.card + 4 + (D + 1)

/-- A finite layout for every coefficient specialization of a fixed input format.
The smaller set V holds actual states. U also covers candidate terms before cancellation. -/
theorem exists_uniform_layout (k : ℕ) (S : Finset (Fin (n + 1) →₀ ℕ)) :
    ∃ (V U : Finset (Fin (n + 1) →₀ ℕ)) (L : ℕ), S ⊆ V ∧ V ⊆ U ∧
      (∀ a ⊆ V, ∀ b ⊆ V, sCand lex a b ⊆ U ∧ rCand lex a b ⊆ U) ∧
      ∀ gens : List (MvPolynomial (Fin (n + 1)) ℚ), gens.length ≤ k →
        (∀ f ∈ gens, f.support ⊆ S) →
        ∀ a ∈ reach (anext_wf lex) ((initial lex gens).map support),
          a.basis.length < L ∧ ∀ t ∈ a.polys, t ⊆ V := by
  let roots := ((format_finite k S).image absInit).toFinset
  let T := roots.biUnion (reach (anext_wf lex))
  let V := S ∪ T.biUnion State.monomials
  let U := V ∪ V.powerset.biUnion fun a =>
    V.powerset.biUnion fun b => sCand lex a b ∪ rCand lex a b
  refine ⟨V, U, T.sup (fun a => a.basis.length) + 1, Finset.subset_union_left,
    Finset.subset_union_left, ?_, ?_⟩
  · intro a ha b hb
    have hc : sCand lex a b ∪ rCand lex a b ⊆ U := by
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_powerset.mpr ha, Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_powerset.mpr hb, he⟩⟩)
    exact ⟨Finset.Subset.trans Finset.subset_union_left hc,
      Finset.Subset.trans Finset.subset_union_right hc⟩
  · intro gens hk hS a ha
    have hi : (initial lex gens).map support ∈ roots := by
      unfold roots
      rw [initial_map, Set.Finite.mem_toFinset]
      exact ⟨_, ⟨by simpa using hk, by simpa using hS⟩, rfl⟩
    have ht : a ∈ T := Finset.mem_biUnion.mpr ⟨_, hi, ha⟩
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x.basis.length) ht), ?_⟩
    intro t h e he
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨a, ht, ?_⟩
    simp only [State.monomials, Finset.mem_biUnion, List.mem_toFinset, id_eq]
    exact ⟨t, h, he⟩

section Layout

variable {U : Finset (Fin (n + 1) →₀ ℕ)} {L D : ℕ}

def monIdx (e : U) : Fin U.card := U.equivFin e

private theorem monIdx_injective : Function.Injective (monIdx (U := U)) :=
  U.equivFin.injective

def basisReg (idx : Fin L) (e : U) : Fin (nRegs U L D) :=
  ⟨idx.val * U.card + (monIdx e).val, by
    unfold nRegs
    have h1 : idx.val * U.card + (monIdx e).val < (idx.val + 1) * U.card := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _
    have h2 : (idx.val + 1) * U.card ≤ L * U.card := Nat.mul_le_mul_right _ idx.isLt
    have h3 : L * U.card ≤ (L + 3) * U.card := Nat.mul_le_mul_right _ (by omega)
    omega⟩

def pReg (e : U) : Fin (nRegs U L D) :=
  ⟨L * U.card + (monIdx e).val, by
    unfold nRegs
    have h1 : L * U.card + (monIdx e).val < (L + 1) * U.card := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _
    have h2 : (L + 1) * U.card ≤ (L + 3) * U.card := Nat.mul_le_mul_right _ (by omega)
    omega⟩

def rReg (e : U) : Fin (nRegs U L D) :=
  ⟨(L + 1) * U.card + (monIdx e).val, by
    unfold nRegs
    have h1 : (L + 1) * U.card + (monIdx e).val < (L + 2) * U.card := by
      rw [show L + 2 = (L + 1) + 1 from rfl, Nat.add_mul (L + 1), one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _
    have h2 : (L + 2) * U.card ≤ (L + 3) * U.card := Nat.mul_le_mul_right _ (by omega)
    omega⟩

def scratchReg (e : U) : Fin (nRegs U L D) :=
  ⟨(L + 2) * U.card + (monIdx e).val, by
    unfold nRegs
    have h1 : (L + 2) * U.card + (monIdx e).val < (L + 3) * U.card := by
      rw [show L + 3 = (L + 2) + 1 from rfl, Nat.add_mul (L + 2), one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _
    omega⟩

def tmp0 : Fin (nRegs U L D) := ⟨(L + 3) * U.card + 0, by unfold nRegs; omega⟩
def tmp1 : Fin (nRegs U L D) := ⟨(L + 3) * U.card + 1, by unfold nRegs; omega⟩
def tmp2 : Fin (nRegs U L D) := ⟨(L + 3) * U.card + 2, by unfold nRegs; omega⟩

def outReg (d : Fin (D + 1)) : Fin (nRegs U L D) :=
  ⟨(L + 3) * U.card + 4 + d.val, by unfold nRegs; omega⟩

theorem basisReg_inj {i j : Fin L} {e₁ e₂ : U}
    (h : basisReg (D := D) i e₁ = basisReg (D := D) j e₂) : i = j ∧ e₁ = e₂ := by
  have hv : i.val * U.card + (monIdx e₁).val = j.val * U.card + (monIdx e₂).val :=
    congrArg Fin.val h
  have hc : 0 < U.card := Nat.pos_of_ne_zero (fun h0 => by have := (monIdx e₁).isLt; omega)
  have hq : (i.val * U.card + (monIdx e₁).val) / U.card =
      (j.val * U.card + (monIdx e₂).val) / U.card := congrArg (· / U.card) hv
  rw [Nat.mul_comm i.val, Nat.mul_comm j.val, Nat.mul_add_div hc, Nat.mul_add_div hc,
    Nat.div_eq_of_lt (monIdx e₁).isLt, Nat.div_eq_of_lt (monIdx e₂).isLt, add_zero, add_zero] at hq
  have hi : i = j := Fin.ext hq
  subst hi
  have hm : (monIdx e₁).val = (monIdx e₂).val := Nat.add_left_cancel hv
  exact ⟨rfl, monIdx_injective (Fin.ext hm)⟩

theorem pReg_inj {e₁ e₂ : U} (h : pReg (L := L) (D := D) e₁ = pReg e₂) : e₁ = e₂ := by
  have hv : L * U.card + (monIdx e₁).val = L * U.card + (monIdx e₂).val := congrArg Fin.val h
  exact monIdx_injective (Fin.ext (Nat.add_left_cancel hv))

theorem rReg_inj {e₁ e₂ : U} (h : rReg (L := L) (D := D) e₁ = rReg e₂) : e₁ = e₂ := by
  have hv : (L + 1) * U.card + (monIdx e₁).val = (L + 1) * U.card + (monIdx e₂).val :=
    congrArg Fin.val h
  exact monIdx_injective (Fin.ext (Nat.add_left_cancel hv))

theorem scratchReg_inj {e₁ e₂ : U} (h : scratchReg (L := L) (D := D) e₁ = scratchReg e₂) :
    e₁ = e₂ := by
  have hv : (L + 2) * U.card + (monIdx e₁).val = (L + 2) * U.card + (monIdx e₂).val :=
    congrArg Fin.val h
  exact monIdx_injective (Fin.ext (Nat.add_left_cancel hv))

theorem outReg_inj {d₁ d₂ : Fin (D + 1)} (h : outReg (U := U) (L := L) d₁ = outReg d₂) :
    d₁ = d₂ := by
  have hv : (L + 3) * U.card + 4 + d₁.val = (L + 3) * U.card + 4 + d₂.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel hv)

-- Pairwise disjointness between register banks
private theorem basisReg_lt (i : Fin L) (e : U) : (basisReg (D := D) i e).val < L * U.card := by
  show i.val * U.card + (monIdx e).val < L * U.card
  calc i.val * U.card + (monIdx e).val < (i.val + 1) * U.card := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _
    _ ≤ L * U.card := Nat.mul_le_mul_right _ i.isLt

private theorem pReg_range (e : U) :
    L * U.card ≤ (pReg (L := L) (D := D) e).val ∧
    (pReg (L := L) (D := D) e).val < (L + 1) * U.card := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  show L * U.card + (monIdx e).val < (L + 1) * U.card
  rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _

private theorem rReg_range (e : U) :
    (L + 1) * U.card ≤ (rReg (L := L) (D := D) e).val ∧
    (rReg (L := L) (D := D) e).val < (L + 2) * U.card := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  show (L + 1) * U.card + (monIdx e).val < (L + 2) * U.card
  rw [Nat.add_mul (L + 1) 1, one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _

private theorem scratchReg_range (e : U) :
    (L + 2) * U.card ≤ (scratchReg (L := L) (D := D) e).val ∧
    (scratchReg (L := L) (D := D) e).val < (L + 3) * U.card := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  show (L + 2) * U.card + (monIdx e).val < (L + 3) * U.card
  rw [Nat.add_mul (L + 2) 1, one_mul]; exact Nat.add_lt_add_left (monIdx e).isLt _

/-- Representation of a multivariate polynomial `p` supported in `U` in a register bank `slot`. -/
def RepPoly (slot : U → Fin (nRegs U L D)) (p : MvPolynomial (Fin (n + 1)) ℚ)
    (reg : Fin (nRegs U L D) → Fraction) : Prop :=
  p.support ⊆ U ∧ ∀ e : U, (reg (slot e)).value = p.coeff e.1

/-- Representation of a concrete Buchberger `State` in `Fin (nRegs U L D) → Fraction`. -/
def RepState (st : State (MvPolynomial (Fin (n + 1)) ℚ))
    (reg : Fin (nRegs U L D) → Fraction) : Prop :=
  st.basis.length ≤ L ∧
  (∀ idx : Fin L, ∀ h : idx.val < st.basis.length,
    RepPoly (basisReg idx) (st.basis[idx.val]) reg) ∧
  match st.phase with
  | .idle => True
  | .div _ _ p r => RepPoly pReg p reg ∧ RepPoly rReg r reg

/-- Branch on zero for each monomial in `es` to discover the support subset of `p`. -/
def branchSupport (slot : U → Fin (nRegs U L D)) :
    List U → Finset (Fin (n + 1) →₀ ℕ) →
    (Finset (Fin (n + 1) →₀ ℕ) → RatProg s (nRegs U L D)) → RatProg s (nRegs U L D)
  | [], acc, cont => cont acc
  | e :: es, acc, cont =>
      .branchZero (slot e)
        (branchSupport slot es acc cont)
        (branchSupport slot es (insert e.1 acc) cont)

theorem branchSupport_eval {slot : U → Fin (nRegs U L D)}
    {p : MvPolynomial (Fin (n + 1)) ℚ} {reg : Fin (nRegs U L D) → Fraction}
    (hp : RepPoly slot p reg) (es : List U) (acc : Finset (Fin (n + 1) →₀ ℕ))
    (cont : Finset (Fin (n + 1) →₀ ℕ) → RatProg s (nRegs U L D)) (b : RHS s) :
    let found := acc ∪ ((es.filter fun e => p.coeff e.1 ≠ 0).map Subtype.val).toFinset
    RatProg.eval (branchSupport slot es acc cont) b reg = RatProg.eval (cont found) b reg ∧
    (RatProg.Safe (branchSupport slot es acc cont) b reg ↔ RatProg.Safe (cont found) b reg) := by
  induction es generalizing acc with
  | nil => simp [branchSupport]
  | cons e es ih =>
    simp only [branchSupport, RatProg.eval, RatProg.Safe]
    have hiff : (reg (slot e)).num = 0 ↔ p.coeff e.1 = 0 := by
      rw [num_eq_zero_iff_value_eq_zero, hp.2 e]
    by_cases h0 : p.coeff e.1 = 0
    · have hnum : (reg (slot e)).num = 0 := hiff.mpr h0
      rw [ite_eq_left hnum, ite_eq_left hnum]
      obtain ⟨he, hs⟩ := ih acc
      have hset : acc ∪ (((e :: es).filter fun e => p.coeff e.1 ≠ 0).map Subtype.val).toFinset =
          acc ∪ ((es.filter fun e => p.coeff e.1 ≠ 0).map Subtype.val).toFinset := by
        simp [h0]
      rw [hset]; exact ⟨he, hs⟩
    · have hnum : (reg (slot e)).num ≠ 0 := fun h => h0 (hiff.mp h)
      rw [ite_eq_right hnum, ite_eq_right hnum]
      obtain ⟨he, hs⟩ := ih (insert e.1 acc)
      have hset : acc ∪ (((e :: es).filter fun e => p.coeff e.1 ≠ 0).map Subtype.val).toFinset =
          insert e.1 acc ∪ ((es.filter fun e => p.coeff e.1 ≠ 0).map Subtype.val).toFinset := by
        ext x; simp [h0]
      rw [hset]; exact ⟨he, hs⟩

theorem branchSupport_exact {slot : U → Fin (nRegs U L D)}
    {p : MvPolynomial (Fin (n + 1)) ℚ} {reg : Fin (nRegs U L D) → Fraction}
    (hp : RepPoly slot p reg) {cand : Finset (Fin (n + 1) →₀ ℕ)}
    (hcand : p.support ⊆ cand)
    (cont : Finset (Fin (n + 1) →₀ ℕ) → RatProg s (nRegs U L D)) (b : RHS s) :
    let es : List U := (cand ∩ U).attach.toList.map fun x => ⟨x.1, (Finset.mem_inter.mp x.2).2⟩
    RatProg.eval (branchSupport slot es ∅ cont) b reg = RatProg.eval (cont p.support) b reg ∧
    (RatProg.Safe (branchSupport slot es ∅ cont) b reg ↔ RatProg.Safe (cont p.support) b reg) := by
  intro es
  obtain ⟨he, hs⟩ := branchSupport_eval hp es ∅ cont b
  have hfound : ∅ ∪ ((es.filter fun e => p.coeff e.1 ≠ 0).map Subtype.val).toFinset = p.support := by
    ext x
    simp only [Finset.empty_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, mem_support_iff, es]
    constructor
    · rintro ⟨_, ⟨⟨⟨y, hy⟩, -, rfl⟩, hne⟩, rfl⟩
      exact hne
    · intro hne
      have hxU : x ∈ U := hp.1 (mem_support_iff.mpr hne)
      have hxc : x ∈ cand := hcand (mem_support_iff.mpr hne)
      refine ⟨⟨x, hxU⟩, ⟨⟨⟨x, Finset.mem_inter.mpr ⟨hxc, hxU⟩⟩, ?_, rfl⟩, hne⟩, rfl⟩
      exact Finset.mem_toList.mpr (Finset.mem_attach _ _)
  rw [hfound] at he hs
  exact ⟨he, hs⟩

/-- Write `0` to every register in `slot`, leaving all other registers untouched. -/
def zeroPolyProg (slot : U → Fin (nRegs U L D)) : RatProg s (nRegs U L D) :=
  RatProg.seqList (U.attach.toList.map fun e => .loadConst (slot e) fracZero)

theorem zeroPolyProg_spec (slot : U → Fin (nRegs U L D)) (hslot : Function.Injective slot)
    (b : RHS s) (reg : Fin (nRegs U L D) → Fraction) :
    RatProg.Safe (zeroPolyProg slot) b reg ∧
    RepPoly slot 0 (RatProg.eval (zeroPolyProg slot) b reg) ∧
    (∀ r, (∀ e, slot e ≠ r) → RatProg.eval (zeroPolyProg slot) b reg r = reg r) := by
  suffices h : ∀ (l : List U) (reg : Fin (nRegs U L D) → Fraction),
      RatProg.Safe (RatProg.seqList (l.map fun e => .loadConst (slot e) fracZero)) b reg ∧
      (∀ e ∈ l, RatProg.eval (RatProg.seqList (l.map fun e => .loadConst (slot e) fracZero)) b reg (slot e) = fracZero) ∧
      (∀ r, (∀ e ∈ l, slot e ≠ r) → RatProg.eval (RatProg.seqList (l.map fun e => .loadConst (slot e) fracZero)) b reg r = reg r) by
    obtain ⟨hs, hval, hoth⟩ := h U.attach.toList reg
    refine ⟨hs, ⟨by simp, fun e => ?_⟩, fun r hr => hoth r (fun e _ => hr e)⟩
    unfold zeroPolyProg
    rw [hval e (Finset.mem_toList.mpr (Finset.mem_attach _ e))]; simp
  intro l
  induction l with
  | nil => intro reg; simp
  | cons e es ih =>
    intro reg
    obtain ⟨hs, hval, hoth⟩ := ih (Function.update reg (slot e) fracZero)
    refine ⟨⟨trivial, hs⟩, fun e' he' => ?_, fun r hr => ?_⟩
    · simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.eval]
      rcases List.mem_cons.mp he' with heq | hmem
      · subst e'
        by_cases hin : e ∈ es
        · exact hval e hin
        · rw [hoth (slot e) (fun x hx hEq => hin (hslot hEq ▸ hx)), Function.update_self]
      · exact hval e' hmem
    · simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.eval]
      rw [hoth r (fun x hx => hr x (List.mem_cons_of_mem _ hx)),
        Function.update_of_ne (Ne.symm (hr e (List.mem_cons_self ..)))]

/-- Copy polynomial from `src` to `dst` (for disjoint banks). -/
def copyPolyProg (src dst : U → Fin (nRegs U L D)) : RatProg s (nRegs U L D) :=
  RatProg.seqList (U.attach.toList.map fun e => .copy (src e) (dst e))

theorem copyPolyProg_spec {src dst : U → Fin (nRegs U L D)}
    (hdst : Function.Injective dst) (hdisj : ∀ e₁ e₂, src e₁ ≠ dst e₂)
    (b : RHS s) (reg : Fin (nRegs U L D) → Fraction) :
    RatProg.Safe (copyPolyProg src dst) b reg ∧
    (∀ e, RatProg.eval (copyPolyProg src dst) b reg (dst e) = reg (src e)) ∧
    (∀ r, (∀ e, dst e ≠ r) → RatProg.eval (copyPolyProg src dst) b reg r = reg r) := by
  suffices h : ∀ (l : List U) (reg : Fin (nRegs U L D) → Fraction),
      RatProg.Safe (RatProg.seqList (l.map fun e => .copy (src e) (dst e))) b reg ∧
      (∀ e ∈ l, RatProg.eval (RatProg.seqList (l.map fun e => .copy (src e) (dst e))) b reg (dst e) = reg (src e)) ∧
      (∀ r, (∀ e ∈ l, dst e ≠ r) → RatProg.eval (RatProg.seqList (l.map fun e => .copy (src e) (dst e))) b reg r = reg r) by
    obtain ⟨hs, hval, hoth⟩ := h U.attach.toList reg
    exact ⟨hs, fun e => hval e (Finset.mem_toList.mpr (Finset.mem_attach _ e)),
      fun r hr => hoth r (fun e _ => hr e)⟩
  intro l
  induction l with
  | nil => intro reg; simp
  | cons e es ih =>
    intro reg
    obtain ⟨hs, hval, hoth⟩ := ih (Function.update reg (dst e) (reg (src e)))
    refine ⟨⟨trivial, hs⟩, fun e' he' => ?_, fun r hr => ?_⟩
    · simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.eval]
      rcases List.mem_cons.mp he' with heq | hmem
      · subst e'
        by_cases hin : e ∈ es
        · rw [hval e hin, Function.update_of_ne (hdisj e e)]
        · rw [hoth (dst e) (fun x hx hEq => hin (hdst hEq ▸ hx)), Function.update_self]
      · rw [hval e' hmem, Function.update_of_ne (hdisj e' e)]
    · simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.eval]
      rw [hoth r (fun x hx => hr x (List.mem_cons_of_mem _ hx)),
        Function.update_of_ne (Ne.symm (hr e (List.mem_cons_self ..)))]

/-- Normalize polynomial in `src` (with leading monomial `dr`) into `dst` (disjoint from `src`). -/
def normalizePolyProg (src dst : U → Fin (nRegs U L D)) (dr : U) : RatProg s (nRegs U L D) :=
  RatProg.seqList (U.attach.toList.map fun e => .div (src e) (src dr) (dst e))

theorem normalizePolyProg_spec {src dst : U → Fin (nRegs U L D)}
    (hdst : Function.Injective dst) (hdisj : ∀ e₁ e₂, src e₁ ≠ dst e₂)
    {p : MvPolynomial (Fin (n + 1)) ℚ} {dr : U}
    {reg : Fin (nRegs U L D) → Fraction} (hp : RepPoly src p reg)
    (hdr : dr.1 = lex.degree p) (hp0 : p ≠ 0) (b : RHS s) :
    RatProg.Safe (normalizePolyProg src dst dr) b reg ∧
    RepPoly dst (normalize lex p) (RatProg.eval (normalizePolyProg src dst dr) b reg) ∧
    (∀ r, (∀ e, dst e ≠ r) → RatProg.eval (normalizePolyProg src dst dr) b reg r = reg r) := by
  have hlc_ne : (reg (src dr)).num ≠ 0 := by
    rw [ne_eq, num_eq_zero_iff_value_eq_zero, hp.2 dr, hdr]
    exact lex.leadingCoeff_ne_zero_iff.mpr hp0
  suffices h : ∀ (l : List U) (reg' : Fin (nRegs U L D) → Fraction),
      (∀ e, reg' (src e) = reg (src e)) →
      RatProg.Safe (RatProg.seqList (l.map fun e => .div (src e) (src dr) (dst e))) b reg' ∧
      (∀ e ∈ l, (RatProg.eval (RatProg.seqList (l.map fun e => .div (src e) (src dr) (dst e))) b reg' (dst e)).value =
        (normalize lex p).coeff e.1) ∧
      (∀ r, (∀ e ∈ l, dst e ≠ r) → RatProg.eval (RatProg.seqList (l.map fun e => .div (src e) (src dr) (dst e))) b reg' r = reg' r) by
    obtain ⟨hs, hval, hoth⟩ := h U.attach.toList reg (fun _ => rfl)
    refine ⟨hs, ⟨by rw [support_normalize lex hp0]; exact hp.1, fun e =>
      hval e (Finset.mem_toList.mpr (Finset.mem_attach _ e))⟩,
      fun r hr => hoth r (fun e _ => hr e)⟩
  intro l
  induction l with
  | nil => intro reg' _; simp
  | cons e es ih =>
    intro reg' hreg'
    have hstep : ∀ e', Function.update reg' (dst e) (safeDiv (reg' (src e)) (reg' (src dr))) (src e') = reg (src e') := by
      intro e'; rw [Function.update_of_ne (hdisj e' e), hreg' e']
    obtain ⟨hs, hval, hoth⟩ := ih _ hstep
    refine ⟨⟨by simp only [RatProg.Safe]; rw [hreg' dr]; exact hlc_ne, hs⟩, fun e' he' => ?_, fun r hr => ?_⟩
    · simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.eval]
      rcases List.mem_cons.mp he' with heq | hmem
      · subst e'
        by_cases hin : e ∈ es
        · exact hval e hin
        · rw [hoth (dst e) (fun x hx hEq => hin (hdst hEq ▸ hx)), Function.update_self,
            hreg' e, hreg' dr, safeDiv_value hlc_ne, hp.2 e, hp.2 dr, hdr]
          simp [Eliminate.normalize, coeff_C_mul, div_eq_inv_mul, leadingCoeff]
      · exact hval e' hmem
    · simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.eval]
      rw [hoth r (fun x hx => hr x (List.mem_cons_of_mem _ hx)),
        Function.update_of_ne (Ne.symm (hr e (List.mem_cons_self ..)))]

private theorem basis_lt_p (i : Fin L) (x y : U) :
    basisReg (D := D) i x < pReg y :=
  Fin.lt_def.mpr (lt_of_lt_of_le (basisReg_lt i x) (pReg_range y).1)

private theorem p_lt_r (x y : U) :
    pReg (L := L) (D := D) x < rReg y :=
  Fin.lt_def.mpr (lt_of_lt_of_le (pReg_range x).2 (rReg_range y).1)

def shiftedProduct (i j : Fin L) (da db e : U) (dst : Fin (nRegs U L D)) :
    RatProg s (nRegs U L D) :=
  if h : db.1 - da.1 ≤ e.1 ∧ e.1 - (db.1 - da.1) ∈ U then
    .mul (basisReg j db) (basisReg i ⟨_, h.2⟩) dst
  else .loadConst dst fracZero

theorem shiftedProduct_spec (i j : Fin L) (da db e : U) (dst : Fin (nRegs U L D))
    (b : RHS s) {f g : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hf : RepPoly (basisReg i) f reg) (hg : RepPoly (basisReg j) g reg)
    (ha : da.1 = lex.degree f) (hb : db.1 = lex.degree g) :
    let c := shiftedProduct (s := s) i j da db e dst
    RatProg.Safe c b reg ∧ (RatProg.eval c b reg dst).value =
      (monomial (lex.degree g - lex.degree f) (lex.leadingCoeff g) * f).coeff e.1 ∧
    ∀ k, k ≠ dst → RatProg.eval c b reg k = reg k := by
  dsimp only [shiftedProduct]
  rw [coeff_monomial_mul', ← ha, ← hb]
  split
  · rename_i h
    refine ⟨trivial, ?_, fun k hk => ?_⟩
    · simp only [RatProg.eval, Function.update_self, Fraction.mul_value, hg.2, hf.2, ite_eq_left h.1]
      rw [hb]
      rfl
    · simp only [RatProg.eval, Function.update_of_ne hk]
  · rename_i h
    refine ⟨trivial, ?_, fun k hk => ?_⟩
    · simp only [RatProg.eval, Function.update_self, fracZero_value]
      split
      · rename_i hle
        have hz : f.coeff (e.1 - (db.1 - da.1)) = 0 := by
          by_contra hn
          exact h ⟨hle, hf.1 (mem_support_iff.mpr hn)⟩
        rw [hz, mul_zero]
      · rfl
    · simp only [RatProg.eval, Function.update_of_ne hk]

/-- The remainder bank is cleared immediately after forming the S-polynomial. -/
def sCoeff (i j : Fin L) (da db e : U) : RatProg s (nRegs U L D) :=
  .seq (shiftedProduct i j da db e (pReg e))
    (.seq (shiftedProduct j i db da e (rReg e)) (.sub (pReg e) (rReg e) (pReg e)))

theorem sCoeff_spec (i j : Fin L) (da db e : U) (b : RHS s)
    {f g : MvPolynomial (Fin (n + 1)) ℚ} {reg : Fin (nRegs U L D) → Fraction}
    (hf : RepPoly (basisReg i) f reg) (hg : RepPoly (basisReg j) g reg)
    (ha : da.1 = lex.degree f) (hb : db.1 = lex.degree g) :
    let c : RatProg s (nRegs U L D) := sCoeff i j da db e
    RatProg.Safe c b reg ∧ (RatProg.eval c b reg (pReg e)).value =
      (lex.sPolynomial f g).coeff e.1 ∧
    ∀ k, k ≠ pReg e → k ≠ rReg e → RatProg.eval c b reg k = reg k := by
  let t := RatProg.eval (shiftedProduct i j da db e (pReg e)) b reg
  obtain ⟨hs, hv, ho⟩ := shiftedProduct_spec i j da db e (pReg e) b hf hg ha hb
  have hf' : RepPoly (basisReg i) f t :=
    ⟨hf.1, fun x => by unfold t; rw [ho _ (ne_of_lt (basis_lt_p i x e)), hf.2]⟩
  have hg' : RepPoly (basisReg j) g t :=
    ⟨hg.1, fun x => by unfold t; rw [ho _ (ne_of_lt (basis_lt_p j x e)), hg.2]⟩
  obtain ⟨hs', hv', ho'⟩ := shiftedProduct_spec j i db da e (rReg e) b hg' hf' hb ha
  let u := RatProg.eval (shiftedProduct j i db da e (rReg e)) b t
  refine ⟨⟨hs, hs', trivial⟩, ?_, fun k hk hk' => ?_⟩
  · change (Function.update u (pReg e) ((u (pReg e)).sub (u (rReg e))) (pReg e)).value = _
    rw [Function.update_self, Fraction.sub_value, sPolynomial, coeff_sub]
    unfold u
    rw [ho' _ (ne_of_lt (p_lt_r e e)), hv']
    exact congrArg (fun z : ℚ => z - _) hv
  · change Function.update u (pReg e) ((u (pReg e)).sub (u (rReg e))) k = _
    rw [Function.update_of_ne hk]
    unfold u
    rw [ho' k hk']
    exact ho k hk

theorem sList_spec (i j : Fin L) (da db : U) (es : List U) (b : RHS s)
    {f g : MvPolynomial (Fin (n + 1)) ℚ} {reg : Fin (nRegs U L D) → Fraction}
    (hf : RepPoly (basisReg i) f reg) (hg : RepPoly (basisReg j) g reg)
    (ha : da.1 = lex.degree f) (hb : db.1 = lex.degree g) :
    let c : RatProg s (nRegs U L D) := RatProg.seqList (es.map (sCoeff i j da db))
    RatProg.Safe c b reg ∧
    (∀ e ∈ es, (RatProg.eval c b reg (pReg e)).value = (lex.sPolynomial f g).coeff e.1) ∧
    ∀ k, (∀ e ∈ es, pReg e ≠ k) → (∀ e, rReg e ≠ k) → RatProg.eval c b reg k = reg k := by
  induction es generalizing reg with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hs, hv, ho⟩ := sCoeff_spec i j da db e b hf hg ha hb
    have hm (k : Fin L) (x : U) := ho (basisReg k x) (ne_of_lt (basis_lt_p k x e))
      (ne_of_lt ((basis_lt_p k x e).trans (p_lt_r e e)))
    obtain ⟨hs', hv', ho'⟩ := ih (reg := RatProg.eval (sCoeff i j da db e) b reg)
      ⟨hf.1, fun x => by rw [hm, hf.2]⟩ ⟨hg.1, fun x => by rw [hm, hg.2]⟩
    simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.safe_seqList_cons]
    refine ⟨⟨hs, hs'⟩, fun x hx => ?_, fun k hk hr => ?_⟩
    · rcases List.mem_cons.mp hx with he | hmem
      · subst x
        by_cases hmem : e ∈ es
        · exact hv' e hmem
        rw [ho' (pReg e) (fun y hy heq => hmem (pReg_inj heq ▸ hy))
          (fun y => ne_of_gt (p_lt_r e y))]
        exact hv
      · exact hv' x hmem
    · rw [ho' k (fun y hy => hk y (List.mem_cons_of_mem _ hy)) hr]
      exact ho k (Ne.symm (hk e (List.mem_cons_self ..))) (Ne.symm (hr e))

def sPolyProg (i j : ℕ) (sa sb : Finset (Fin (n + 1) →₀ ℕ)) : RatProg s (nRegs U L D) :=
  if h : i < L ∧ j < L ∧ sa ≠ ∅ ∧ sb ≠ ∅ ∧ adeg lex sa ∈ U ∧ adeg lex sb ∈ U then
    let da : U := ⟨adeg lex sa, h.2.2.2.2.1⟩
    let db : U := ⟨adeg lex sb, h.2.2.2.2.2⟩
    .seq (RatProg.seqList (U.attach.toList.map (sCoeff ⟨i, h.1⟩ ⟨j, h.2.1⟩ da db)))
      (zeroPolyProg rReg)
  else .seq (zeroPolyProg pReg) (zeroPolyProg rReg)

/-- Starting a queued pair preserves the basis and initializes the division state. -/
theorem sPolyProg_state (b : RHS s)
    {B : List (MvPolynomial (Fin (n + 1)) ℚ)} {q : List (ℕ × ℕ)} {i j : ℕ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hr : RepState ⟨B, (i, j) :: q, .idle⟩ reg)
    (hi : i < B.length) (hj : j < B.length)
    (hf0 : B[i] ≠ 0) (hg0 : B[j] ≠ 0)
    (hcand : sCand lex B[i].support B[j].support ⊆ U) :
    let c : RatProg s (nRegs U L D) := sPolyProg i j B[i].support B[j].support
    RatProg.Safe c b reg ∧
      RepState ⟨B, q, .div i j (lex.sPolynomial B[i] B[j]) 0⟩ (RatProg.eval c b reg) := by
  have hil : i < L := lt_of_lt_of_le hi hr.1
  have hjl : j < L := lt_of_lt_of_le hj hr.1
  have hf := hr.2.1 ⟨i, hil⟩ hi
  have hg := hr.2.1 ⟨j, hjl⟩ hj
  have ha : adeg lex B[i].support ∈ U := by
    rw [← degree_eq_adeg]
    exact hf.1 (lex.degree_mem_support hf0)
  have hb : adeg lex B[j].support ∈ U := by
    rw [← degree_eq_adeg]
    exact hg.1 (lex.degree_mem_support hg0)
  have guard : i < L ∧ j < L ∧ B[i].support ≠ ∅ ∧ B[j].support ≠ ∅ ∧
      adeg lex B[i].support ∈ U ∧ adeg lex B[j].support ∈ U :=
    ⟨hil, hjl, by simpa [support_eq_empty] using hf0,
      by simpa [support_eq_empty] using hg0, ha, hb⟩
  let da : U := ⟨_, ha⟩
  let db : U := ⟨_, hb⟩
  let t := RatProg.eval (RatProg.seqList
    (U.attach.toList.map (sCoeff ⟨i, hil⟩ ⟨j, hjl⟩ da db))) b reg
  obtain ⟨hs, hv, ho⟩ := sList_spec ⟨i, hil⟩ ⟨j, hjl⟩ da db U.attach.toList b hf hg
    (degree_eq_adeg lex B[i]).symm (degree_eq_adeg lex B[j]).symm
  obtain ⟨hz, hzero, hother⟩ := zeroPolyProg_spec rReg (fun _ _ h => rReg_inj h) b t
  simp only [sPolyProg, dite_eq_left guard, RatProg.Safe, RatProg.eval]
  refine ⟨⟨hs, hz⟩, hr.1, ?_, ⟨Finset.Subset.trans
    (support_sPolynomial_subset lex B[i] B[j]) hcand, ?_⟩, hzero⟩
  · intro k hk
    have hrep := hr.2.1 k hk
    refine ⟨hrep.1, fun x => ?_⟩
    have hn (y : U) : rReg (L := L) (D := D) y ≠ basisReg k x :=
      ne_of_gt ((basis_lt_p k x y).trans (p_lt_r y y))
    change (RatProg.eval (zeroPolyProg rReg) b t (basisReg k x)).value = _
    rw [hother _ hn]
    unfold t
    rw [ho _ (fun y _ => ne_of_gt (basis_lt_p k x y)) hn, hrep.2]
  · intro x
    change (RatProg.eval (zeroPolyProg rReg) b t (pReg x)).value = _
    rw [hother _ (fun y => ne_of_gt (p_lt_r x y))]
    exact hv x (Finset.mem_toList.mpr (Finset.mem_attach _ _))

/-- Use the destination itself for the intermediate product. -/
def reduceCoeff (idx : Fin L) (diff : Fin (n + 1) →₀ ℕ) (e : U) :
    RatProg s (nRegs U L D) :=
  if h : diff ≤ e.1 ∧ e.1 - diff ∈ U then
    .seq (.mul tmp0 (basisReg idx ⟨_, h.2⟩) (scratchReg e))
      (.sub (pReg e) (scratchReg e) (scratchReg e))
  else .copy (pReg e) (scratchReg e)

private theorem p_lt_scratch (x y : U) :
    pReg (L := L) (D := D) x < scratchReg y := by
  apply Fin.lt_def.mpr
  exact lt_of_lt_of_le (pReg_range x).2
    ((Nat.mul_le_mul_right U.card (show L + 1 ≤ L + 2 by omega)).trans (scratchReg_range y).1)

private theorem basis_lt_scratch (i : Fin L) (x y : U) :
    basisReg (D := D) i x < scratchReg y := by
  apply Fin.lt_def.mpr
  exact lt_of_lt_of_le (basisReg_lt i x)
    ((Nat.mul_le_mul_right U.card (show L ≤ L + 2 by omega)).trans (scratchReg_range y).1)

private theorem scratch_lt_tmp (x : U) :
    scratchReg (L := L) (D := D) x < tmp0 :=
  Fin.lt_def.mpr (scratchReg_range x).2

theorem reduceCoeff_spec (idx : Fin L) (b : RHS s) (e : U)
    {p g : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hp : RepPoly pReg p reg) (hg : RepPoly (basisReg idx) g reg)
    (ht : (reg tmp0).value = lex.leadingCoeff p / lex.leadingCoeff g) :
    let c : RatProg s (nRegs U L D) := reduceCoeff idx (lex.degree p - lex.degree g) e
    RatProg.Safe c b reg ∧
    (RatProg.eval c b reg (scratchReg e)).value = (reduceBy lex p g).coeff e.1 ∧
    ∀ r, r ≠ scratchReg e → RatProg.eval c b reg r = reg r := by
  dsimp only [reduceCoeff]
  rw [reduceBy, coeff_sub, coeff_monomial_mul']
  split
  · rename_i h
    refine ⟨⟨trivial, trivial⟩, ?_, fun r hr => ?_⟩
    · simp only [RatProg.eval, Function.update_self,
        Function.update_of_ne (ne_of_lt (p_lt_scratch (L := L) (D := D) e e)),
        Fraction.sub_value, Fraction.mul_value, hp.2, hg.2, ht, ite_eq_left h.1]
    · simp only [RatProg.eval, Function.update_of_ne hr]
  · rename_i h
    refine ⟨trivial, ?_, fun r hr => ?_⟩
    · simp only [RatProg.eval, Function.update_self, hp.2]
      split
      · rename_i hle
        have hz : g.coeff (e.1 - (lex.degree p - lex.degree g)) = 0 := by
          by_contra hn
          exact h ⟨hle, hg.1 (mem_support_iff.mpr hn)⟩
        rw [hz, mul_zero, sub_zero]
      · rw [sub_zero]
    · simp only [RatProg.eval, Function.update_of_ne hr]

theorem reduceList_spec (idx : Fin L) (b : RHS s) (es : List U)
    {p g : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hp : RepPoly pReg p reg) (hg : RepPoly (basisReg idx) g reg)
    (ht : (reg tmp0).value = lex.leadingCoeff p / lex.leadingCoeff g) :
    let c : RatProg s (nRegs U L D) :=
      RatProg.seqList (es.map (reduceCoeff idx (lex.degree p - lex.degree g)))
    RatProg.Safe c b reg ∧
    (∀ e ∈ es, (RatProg.eval c b reg (scratchReg e)).value = (reduceBy lex p g).coeff e.1) ∧
    ∀ r, (∀ e ∈ es, scratchReg e ≠ r) → RatProg.eval c b reg r = reg r := by
  induction es generalizing reg with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hs, hv, hf⟩ := reduceCoeff_spec idx b e hp hg ht
    obtain ⟨hs', hv', hf'⟩ := ih (reg := RatProg.eval
      (reduceCoeff idx (lex.degree p - lex.degree g) e) b reg)
      ⟨hp.1, fun x => by rw [hf _ (ne_of_lt (p_lt_scratch x e)), hp.2]⟩
      ⟨hg.1, fun x => by rw [hf _ (ne_of_lt (basis_lt_scratch idx x e)), hg.2]⟩
      (by rw [hf _ (ne_of_gt (scratch_lt_tmp e)), ht])
    simp only [List.map_cons, RatProg.safe_seqList_cons, RatProg.eval_seqList_cons]
    refine ⟨⟨hs, hs'⟩, fun x hx => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hx with he | hm
      · subst x
        by_cases hm : e ∈ es
        · exact hv' e hm
        rw [hf' (scratchReg e) (fun k hk heq => hm (scratchReg_inj heq ▸ hk))]
        exact hv
      · exact hv' x hm
    · rw [hf' r (fun k hk => hr k (List.mem_cons_of_mem _ hk)),
        hf r (Ne.symm (hr e (List.mem_cons_self ..)))]

/-- Compute the reduction in scratch registers before replacing the dividend. -/
def reduceByProg (idx : Fin L) (dp dg : U) : RatProg s (nRegs U L D) :=
  .seq (.div (pReg dp) (basisReg idx dg) tmp0)
    (.seq (RatProg.seqList (U.attach.toList.map (reduceCoeff idx (dp.1 - dg.1))))
      (copyPolyProg scratchReg pReg))

/-- Safe reduction, with a frame condition for the basis and remainder banks. -/
theorem reduceByProg_spec (idx : Fin L) (b : RHS s) (dp dg : U)
    {p g : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hp : RepPoly pReg p reg) (hg : RepPoly (basisReg idx) g reg)
    (hdp : dp.1 = lex.degree p) (hdg : dg.1 = lex.degree g) (hg0 : g ≠ 0)
    (hsupp : (reduceBy lex p g).support ⊆ U) :
    let c : RatProg s (nRegs U L D) := reduceByProg idx dp dg
    RatProg.Safe c b reg ∧ RepPoly pReg (reduceBy lex p g) (RatProg.eval c b reg) ∧
    ∀ r, r ≠ tmp0 → (∀ e, scratchReg e ≠ r) → (∀ e, pReg e ≠ r) →
      RatProg.eval c b reg r = reg r := by
  have hn : (reg (basisReg idx dg)).num ≠ 0 := by
    rw [ne_eq, num_eq_zero_iff_value_eq_zero, hg.2 dg, hdg]
    exact lex.leadingCoeff_ne_zero_iff.mpr hg0
  let t := Function.update reg tmp0 (safeDiv (reg (pReg dp)) (reg (basisReg idx dg)))
  have hp' : RepPoly pReg p t := by
    refine ⟨hp.1, fun x => ?_⟩
    unfold t
    rw [Function.update_of_ne (ne_of_lt ((p_lt_scratch x x).trans (scratch_lt_tmp x))), hp.2]
  have hg' : RepPoly (basisReg idx) g t := by
    refine ⟨hg.1, fun x => ?_⟩
    unfold t
    rw [Function.update_of_ne (ne_of_lt ((basis_lt_scratch idx x x).trans (scratch_lt_tmp x))), hg.2]
  have ht : (t tmp0).value = lex.leadingCoeff p / lex.leadingCoeff g := by
    unfold t
    rw [Function.update_self, safeDiv_value hn, hp.2, hg.2, hdp, hdg]
    rfl
  obtain ⟨hs, hv, hf⟩ := reduceList_spec idx b U.attach.toList hp' hg' ht
  let u := RatProg.eval (RatProg.seqList
    (U.attach.toList.map (reduceCoeff idx (lex.degree p - lex.degree g)))) b t
  obtain ⟨hc, hcv, hcf⟩ := copyPolyProg_spec (src := scratchReg) (dst := pReg)
    (fun _ _ he => pReg_inj he) (fun x y => ne_of_gt (p_lt_scratch y x)) b u
  simp only [reduceByProg, hdp, hdg, RatProg.Safe, RatProg.eval]
  refine ⟨⟨hn, hs, hc⟩, ⟨hsupp, fun x => ?_⟩, fun r hr hscr hpr => ?_⟩
  · change (RatProg.eval (copyPolyProg scratchReg pReg) b u (pReg x)).value = _
    rw [hcv]
    exact hv x (Finset.mem_toList.mpr (Finset.mem_attach _ _))
  · change RatProg.eval (copyPolyProg scratchReg pReg) b u r = _
    rw [hcf r hpr]
    unfold u
    rw [hf r (fun x _ => hscr x)]
    exact Function.update_of_ne hr _ _

/-- A reduction advances the dividend while preserving the basis and remainder. -/
theorem reduceByProg_state (idx : Fin L) (b : RHS s) (dp dg : U)
    {B : List (MvPolynomial (Fin (n + 1)) ℚ)} {q : List (ℕ × ℕ)} {i j : ℕ}
    {p r : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hr : RepState ⟨B, q, .div i j p r⟩ reg)
    (hk : idx.val < B.length)
    (hdp : dp.1 = lex.degree p) (hdg : dg.1 = lex.degree B[idx.val])
    (hg0 : B[idx.val] ≠ 0) (hle : lex.degree B[idx.val] ≤ lex.degree p)
    (hcand : rCand lex p.support B[idx.val].support ⊆ U) :
    let c : RatProg s (nRegs U L D) := reduceByProg idx dp dg
    RatProg.Safe c b reg ∧
      RepState ⟨B, q, .div i j (reduceBy lex p B[idx.val]) r⟩ (RatProg.eval c b reg) := by
  obtain ⟨hs, hp, hf⟩ := reduceByProg_spec idx b dp dg hr.2.2.1 (hr.2.1 idx hk)
    hdp hdg hg0 (Finset.Subset.trans (support_reduceBy_subset lex hg0 hle) hcand)
  refine ⟨hs, hr.1, ?_, hp, hr.2.2.2.1, ?_⟩
  · intro k h
    have hg := hr.2.1 k h
    refine ⟨hg.1, fun x => ?_⟩
    have hb : ∀ y : U, basisReg (D := D) k x < pReg y :=
      fun y => Fin.lt_def.mpr (lt_of_lt_of_le (basisReg_lt k x) (pReg_range y).1)
    rw [hf _ (ne_of_lt ((basis_lt_scratch k x x).trans (scratch_lt_tmp x)))
      (fun y => ne_of_gt (basis_lt_scratch k x y)) (fun y => ne_of_gt (hb y)), hg.2]
  · intro x
    have hrs : ∀ y : U, rReg (L := L) (D := D) x < scratchReg y :=
      fun y => Fin.lt_def.mpr (lt_of_lt_of_le (rReg_range x).2 (scratchReg_range y).1)
    have hpr : ∀ y : U, pReg (L := L) (D := D) y < rReg x :=
      fun y => Fin.lt_def.mpr (lt_of_lt_of_le (pReg_range y).2 (rReg_range x).1)
    rw [hf _ (ne_of_lt ((hrs x).trans (scratch_lt_tmp x)))
      (fun y => ne_of_gt (hrs y)) (fun y => ne_of_lt (hpr y)), hr.2.2.2.2]

/-- Move leading term `dp` from `pReg` to `rReg`: `r := r + lt(p)`, `p := p - lt(p)`. -/
def moveLeadProg (dp : U) : RatProg s (nRegs U L D) :=
  .seq (.add (rReg dp) (pReg dp) (rReg dp))
    (.loadConst (pReg dp) fracZero)

/-- The transfer updates exactly the two selected coefficients. -/
theorem moveLeadProg_spec (dp : U) (b : RHS s) (reg : Fin (nRegs U L D) → Fraction) :
    let pr := pReg (L := L) (D := D) dp
    let rr := rReg (L := L) (D := D) dp
    let result := RatProg.eval (moveLeadProg dp) b reg
    RatProg.Safe (moveLeadProg dp) b reg ∧ result pr = fracZero ∧
      result rr = (reg rr).add (reg pr) ∧
      ∀ i, i ≠ pr → i ≠ rr → result i = reg i := by
  intro pr rr result
  have hne : rr ≠ pr := ne_of_gt (Fin.lt_def.mpr (lt_of_lt_of_le
    (pReg_range (L := L) (D := D) dp).2 (rReg_range (L := L) (D := D) dp).1))
  refine ⟨⟨trivial, trivial⟩, Function.update_self .., ?_, ?_⟩
  · change Function.update (Function.update reg rr ((reg rr).add (reg pr))) pr fracZero rr = _
    rw [Function.update_of_ne hne, Function.update_self]
  · intro i hp hr
    change Function.update (Function.update reg rr ((reg rr).add (reg pr))) pr fracZero i = _
    rw [Function.update_of_ne hp, Function.update_of_ne hr]

/-- Moving the leading term does not require a fresh monomial slot. -/
theorem moveLeadProg_state (b : RHS s) (dp : U)
    {B : List (MvPolynomial (Fin (n + 1)) ℚ)} {q : List (ℕ × ℕ)} {i j : ℕ}
    {p r : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hr : RepState ⟨B, q, .div i j p r⟩ reg) (hd : dp.1 = lex.degree p) :
    let c : RatProg s (nRegs U L D) := moveLeadProg dp
    RatProg.Safe c b reg ∧ RepState
      ⟨B, q, .div i j (p - lex.leadingTerm p) (r + lex.leadingTerm p)⟩
      (RatProg.eval c b reg) := by
  obtain ⟨hs, hp, ha, ho⟩ := moveLeadProg_spec dp b reg
  have hf : RepPoly pReg p reg := hr.2.2.1
  have hg : RepPoly rReg r reg := hr.2.2.2
  refine ⟨hs, hr.1, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    have h := hr.2.1 k hk
    refine ⟨h.1, fun x => ?_⟩
    rw [ho _ (ne_of_lt (basis_lt_p k x dp))
      (ne_of_lt ((basis_lt_p k x dp).trans (p_lt_r dp dp))), h.2]
  · rw [support_sub_leadingTerm]
    intro x hx
    simp only [Finset.mem_erase] at hx
    exact hf.1 hx.2
  · intro x
    by_cases hx : x = dp
    · subst x
      rw [hp, fracZero_value, hd]
      simp [leadingTerm, coeff_monomial, leadingCoeff]
    · have hn : x.val ≠ lex.degree p := fun h => hx (Subtype.ext (h.trans hd.symm))
      rw [ho _ (fun h => hx (pReg_inj h)) (ne_of_lt (p_lt_r x dp)), hf.2]
      simp [leadingTerm, coeff_monomial, Ne.symm hn]
  · apply Finset.Subset.trans (support_add_leadingTerm_subset lex p r)
    rw [← hd]
    intro x hx
    simp only [Finset.mem_insert] at hx
    exact hx.elim (fun he => he.symm ▸ dp.property) (fun hm => hg.1 hm)
  · intro x
    by_cases hx : x = dp
    · subst x
      rw [ha, Fraction.add_value, hg.2, hf.2, hd]
      simp [leadingTerm, coeff_monomial, leadingCoeff]
    · have hn : x.val ≠ lex.degree p := fun h => hx (Subtype.ext (h.trans hd.symm))
      rw [ho _ (ne_of_gt (p_lt_r dp x)) (fun h => hx (rReg_inj h)), hg.2]
      simp [leadingTerm, coeff_monomial, Ne.symm hn]

/-- Write a monic remainder into the next unused basis slot. -/
theorem appendBasis_state (b : RHS s) (dr : U)
    {B : List (MvPolynomial (Fin (n + 1)) ℚ)} {q : List (ℕ × ℕ)} {i j : ℕ}
    {r : MvPolynomial (Fin (n + 1)) ℚ}
    {reg : Fin (nRegs U L D) → Fraction}
    (hr : RepState ⟨B, q, .div i j 0 r⟩ reg) (hd : dr.1 = lex.degree r)
    (hr0 : r ≠ 0) (hspace : B.length < L) :
    let c : RatProg s (nRegs U L D) :=
      normalizePolyProg rReg (basisReg ⟨B.length, hspace⟩) dr
    RatProg.Safe c b reg ∧ RepState
      ⟨B ++ [Eliminate.normalize lex r], q ++ pairs B.length, .idle⟩
      (RatProg.eval c b reg) := by
  let k : Fin L := ⟨B.length, hspace⟩
  have hrp : RepPoly rReg r reg := hr.2.2.2
  obtain ⟨hs, hv, ho⟩ := normalizePolyProg_spec (dst := basisReg k)
    (fun _ _ h => (basisReg_inj h).2)
    (fun x y => ne_of_gt ((basis_lt_p k y x).trans (p_lt_r x x))) hrp hd hr0 b
  refine ⟨hs, ?_, ?_, trivial⟩
  · simpa using hspace
  · intro a h
    change a.val < (B ++ [Eliminate.normalize lex r]).length at h
    change RepPoly (basisReg a) ((B ++ [Eliminate.normalize lex r])[a.val]) _
    by_cases ha : a.val < B.length
    · rw [List.getElem_append_left ha]
      have hprev := hr.2.1 a ha
      refine ⟨hprev.1, fun x => ?_⟩
      have hne : k ≠ a := fun he => (Nat.ne_of_lt ha) (congrArg Fin.val he.symm)
      rw [ho _ (fun y he => hne (basisReg_inj he).1), hprev.2]
    · simp only [List.length_append, List.length_singleton] at h
      have he : a = k := Fin.ext (show a.val = B.length by omega)
      subst a
      rw [List.getElem_append_right (show B.length ≤ k.val from le_rfl)]
      simpa [k] using hv

def lastOnly (supp : Finset (Fin (n + 1) →₀ ℕ)) : Bool :=
  decide (∀ e ∈ supp, ∀ x, x ≠ Fin.last n → e x = 0)

theorem lastOnly_spec (p : MvPolynomial (Fin (n + 1)) ℚ) :
    lastOnly p.support = true ↔ p ∈ Set.range (rename (fun _ : Unit => Fin.last n)) := by
  rw [lastOnly, decide_eq_true_eq]
  constructor
  · intro h
    apply exists_rename_eq_of_vars_subset_range p _ (fun a b _ => Subsingleton.elim a b)
    intro x hx
    obtain ⟨e, he, hx'⟩ := (mem_vars_iff_mem_support _).mp hx
    exact ⟨(), (Classical.byContradiction fun hn => Finsupp.mem_support_iff.mp hx' (h e he x (Ne.symm hn)))⟩
  · rintro ⟨q, rfl⟩ e he x hx
    by_contra hn
    have hv := (mem_vars_iff_mem_support (p := rename (fun _ : Unit => Fin.last n) q) x).mpr
      ⟨e, he, Finsupp.mem_support_iff.mpr hn⟩
    obtain ⟨_, _, heq⟩ := mem_vars_rename _ _ hv
    exact hx heq.symm

def readCoeff (idx : Fin L) (d : Fin (D + 1)) : RatProg s (nRegs U L D) :=
  if he : Finsupp.single (Fin.last n) d.val ∈ U then
    .copy (basisReg idx ⟨_, he⟩) (outReg d)
  else .loadConst (outReg d) fracZero

/-- Copy coefficients from a represented basis entry, including missing monomials. -/
theorem readCoeffs_spec (idx : Fin L) (b : RHS s)
    {p : MvPolynomial (Fin (n + 1)) ℚ} (ds : List (Fin (D + 1)))
    (reg : Fin (nRegs U L D) → Fraction) (hp : RepPoly (basisReg idx) p reg) :
    let prog : RatProg s (nRegs U L D) := RatProg.seqList (ds.map (readCoeff idx))
    RatProg.Safe prog b reg ∧
    (∀ d ∈ ds, (RatProg.eval prog b reg (outReg d)).value =
      p.coeff (Finsupp.single (Fin.last n) d.val)) ∧
    (∀ r, (∀ d ∈ ds, outReg d ≠ r) → RatProg.eval prog b reg r = reg r) := by
  induction ds generalizing reg with
  | nil => simp
  | cons d ds ih =>
    let e := Finsupp.single (Fin.last n) d.val
    let v := if he : e ∈ U then reg (basisReg idx ⟨e, he⟩) else fracZero
    have hv : v.value = p.coeff e := by
      unfold v
      split
      · exact hp.2 _
      · rename_i hn
        rw [fracZero_value, eq_comm]
        exact Classical.byContradiction fun h => hn (hp.1 (mem_support_iff.mpr h))
    have hstep : RatProg.eval (readCoeff idx d) b reg = Function.update reg (outReg d) v := by
      unfold readCoeff v e
      split <;> rfl
    have hs : RatProg.Safe (readCoeff idx d) b reg := by
      unfold readCoeff
      split <;> trivial
    have hrep : RepPoly (basisReg idx) p (Function.update reg (outReg d) v) := by
      refine ⟨hp.1, fun x => ?_⟩
      have hlt := basisReg_lt (D := D) idx x
      have hl : L * U.card ≤ (L + 3) * U.card := Nat.mul_le_mul_right _ (by omega)
      have hn : basisReg (D := D) idx x ≠ outReg d := by
        apply ne_of_lt
        rw [Fin.lt_def]
        change _ < (L + 3) * U.card + 4 + d.val
        omega
      rw [Function.update_of_ne hn, hp.2]
    obtain ⟨ht, hout, hother⟩ := ih _ hrep
    simp only [List.map_cons, RatProg.safe_seqList_cons, RatProg.eval_seqList_cons, hstep]
    refine ⟨⟨hs, ht⟩, fun j hj => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hj with heq | hmem
      · subst j
        by_cases hd : d ∈ ds
        · exact hout d hd
        rw [hother (outReg d) (fun k hk heq => hd (outReg_inj heq ▸ hk)), Function.update_self]
        exact hv
      · exact hout j hmem
    · rw [hother r (fun k hk => hr k (List.mem_cons_of_mem _ hk)),
        Function.update_of_ne (Ne.symm (hr d (List.mem_cons_self ..)))]

/-- Extract the univariate eliminant in the final variable. -/
def extractElimProg (a : State (Finset (Fin (n + 1) →₀ ℕ))) : RatProg s (nRegs U L D) :=
  match a.basis.findIdx? lastOnly with
  | some idx =>
      if h : idx < L then
        RatProg.seqList ((List.finRange (D + 1)).map (readCoeff ⟨idx, h⟩))
      else RatProg.seqList ((List.finRange (D + 1)).map fun d => .loadConst (outReg d) fracZero)
  | none => RatProg.seqList ((List.finRange (D + 1)).map fun d => .loadConst (outReg d) fracZero)

/-- On a represented final basis, extraction agrees coefficientwise with EXT-15. -/
theorem extractElimProg_spec (gens : List (MvPolynomial (Fin (n + 1)) ℚ))
    (hne : eliminant (Fin.last n) gens ≠ 0) (b : RHS s)
    (reg : Fin (nRegs U L D) → Fraction) (hr : RepState (final lex gens) reg) :
    let prog : RatProg s (nRegs U L D) := extractElimProg ((final lex gens).map support)
    RatProg.Safe prog b reg ∧ ∀ d : Fin (D + 1),
      (RatProg.eval prog b reg (outReg d)).value = (eliminant (Fin.last n) gens).coeff d.val := by
  let B := (final lex gens).basis
  let test := fun g : MvPolynomial (Fin (n + 1)) ℚ =>
    decide (g ∈ Set.range (rename (fun _ : Unit => Fin.last n)))
  have heq : (lastOnly ∘ (support (R := ℚ) (σ := Fin (n + 1)))) = test := by
    funext g
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, lastOnly_spec, test, decide_eq_true_eq]
  have hidx : (B.map support).findIdx? lastOnly = B.findIdx? test := by
    rw [List.findIdx?_map, heq]
  unfold eliminant at hne ⊢
  rw [List.find?_eq_bind_findIdx?_getElem?] at hne ⊢
  cases hi : B.findIdx? test with
  | none =>
    unfold B test at hi
    rw [hi] at hne
    exact (hne rfl).elim
  | some i =>
    obtain ⟨hlt, ht, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have hil : i < L := lt_of_lt_of_le hlt hr.1
    have hg : B[i] ∈ Set.range (rename (fun _ : Unit => Fin.last n)) := of_decide_eq_true ht
    have hinv := Function.invFun_eq hg
    obtain ⟨hs, hval, _⟩ := readCoeffs_spec (L := L) ⟨i, hil⟩ b
      (List.finRange (D + 1)) reg (hr.2.1 ⟨i, hil⟩ hlt)
    have hget : B[i]? = some B[i] := List.getElem?_eq_getElem hlt
    simp only [extractElimProg, State.map, ← show B = (final lex gens).basis from rfl,
      hidx, hi, Option.bind_some, hget, dite_eq_left hil]
    refine ⟨hs, fun d => ?_⟩
    rw [coeff_uniqueAlgEquiv, ← coeff_rename_mapDomain (fun _ : Unit => Fin.last n)
      (fun a b _ => Subsingleton.elim a b), hinv, Finsupp.mapDomain_single]
    exact hval d (List.mem_finRange d)

abbrev Abstract (n : ℕ) := State (Finset (Fin (n + 1) →₀ ℕ))
abbrev Concrete (n : ℕ) := State (MvPolynomial (Fin (n + 1)) ℚ)

def candidates (U cand : Finset (Fin (n + 1) →₀ ℕ)) : List U :=
  (cand ∩ U).attach.toList.map fun x => ⟨x.1, (Finset.mem_inter.mp x.2).2⟩

/-- One compiler step, parameterized by the program for the successor. -/
def elimBody (a : Abstract n) (nextAState : Abstract n → RatProg s (nRegs U L D)) :
    RatProg s (nRegs U L D) :=
    match a.phase with
    | .idle =>
      match a.queue with
      | [] => extractElimProg a
      | (i, j) :: q =>
        let sa := a.basis.getD i ∅
        let sb := a.basis.getD j ∅
        let cand := sCand lex sa sb
        let es : List U := candidates U cand
        .seq (sPolyProg i j sa sb)
          (branchSupport pReg es ∅ fun P =>
            nextAState ⟨a.basis, q, .div i j P ∅⟩)
    | .div i j p_supp r_supp =>
      if p_supp = ∅ then
        if r_supp = ∅ then
          nextAState ⟨a.basis, a.queue, .idle⟩
        else
          if hguard : (∀ g ∈ a.basis, ¬ adeg lex g ≤ adeg lex r_supp) ∧
              a.basis.length < L ∧ adeg lex r_supp ∈ U then
            let dr : U := ⟨adeg lex r_supp, hguard.2.2⟩
            let nextA : State (Finset (Fin (n + 1) →₀ ℕ)) :=
              ⟨a.basis ++ [r_supp], a.queue ++ pairs a.basis.length, .idle⟩
            .seq (normalizePolyProg rReg (basisReg ⟨a.basis.length, hguard.2.1⟩) dr)
              (nextAState nextA)
          else .skip
      else
        match a.basis.findIdx? fun g => decide (adeg lex g ≤ adeg lex p_supp) with
        | some idx =>
          if hok : idx < a.basis.length ∧ idx < L ∧
              adeg lex p_supp ∈ U ∧ adeg lex (a.basis.getD idx ∅) ∈ U then
            let g_supp := a.basis.getD idx ∅
            let dp : U := ⟨adeg lex p_supp, hok.2.2.1⟩
            let dg : U := ⟨adeg lex g_supp, hok.2.2.2⟩
            let cand := rCand lex p_supp g_supp
            let es : List U := candidates U cand
            .seq (reduceByProg ⟨idx, hok.2.1⟩ dp dg)
              (branchSupport pReg es ∅ fun P =>
                nextAState ⟨a.basis, a.queue, .div i j P r_supp⟩)
          else .skip
        | none =>
          if hdp : adeg lex p_supp ∈ U then
            let dp : U := ⟨adeg lex p_supp, hdp⟩
            let cand := insert dp.1 r_supp
            let es : List U := candidates U cand
            .seq (moveLeadProg dp)
              (branchSupport rReg es ∅ fun R' =>
                nextAState ⟨a.basis, a.queue, .div i j (p_supp.erase dp.1) R'⟩)
          else .skip

/-- Only abstract successors are used in the well-founded recursion. -/
def elimFrom (a : Abstract n) : RatProg s (nRegs U L D) :=
  (anext_wf lex).fix (C := fun _ => RatProg s (nRegs U L D)) (fun x ih =>
    elimBody x (fun y => if h : y ∈ anext lex x then ih y h else .skip)) a

theorem elimFrom_eq (a : Abstract n) :
    elimFrom (s := s) (U := U) (L := L) (D := D) a =
    elimBody a (fun y => if y ∈ anext lex a then elimFrom y else .skip) := by
  unfold elimFrom
  rw [WellFounded.fix_eq]
  simp only [dite_eq_ite]

def Ensures (b : RHS s) (reg : Fin (nRegs U L D) → Fraction)
    (post : (Fin (nRegs U L D) → Fraction) → Prop) (c : RatProg s (nRegs U L D)) :=
  RatProg.Safe c b reg ∧ post (RatProg.eval c b reg)

theorem ensures_branch {slot : U → Fin (nRegs U L D)}
    {p : MvPolynomial (Fin (n + 1)) ℚ} {reg : Fin (nRegs U L D) → Fraction}
    {post : (Fin (nRegs U L D) → Fraction) → Prop} {b : RHS s}
    (hp : RepPoly slot p reg) {cand : Finset (Fin (n + 1) →₀ ℕ)}
    (hc : p.support ⊆ cand)
    {cont : Finset (Fin (n + 1) →₀ ℕ) → RatProg s (nRegs U L D)}
    (h : Ensures b reg post (cont p.support)) :
    Ensures b reg post (branchSupport slot
      (candidates U cand) ∅ cont) := by
  obtain ⟨he, hs⟩ := branchSupport_exact hp hc cont b
  unfold Ensures candidates
  rw [he, hs]
  exact h

theorem ensures_seq {b : RHS s} {reg : Fin (nRegs U L D) → Fraction}
    {post : (Fin (nRegs U L D) → Fraction) → Prop} {c d : RatProg s (nRegs U L D)}
    (hc : RatProg.Safe c b reg) (hd : Ensures b (RatProg.eval c b reg) post d) :
    Ensures b reg post (.seq c d) := ⟨⟨hc, hd.1⟩, hd.2⟩

set_option maxHeartbeats 500000 in
theorem elimBody_step {V : Finset (Fin (n + 1) →₀ ℕ)}
    {J : Ideal (MvPolynomial (Fin (n + 1)) ℚ)} {st : Concrete n}
    (hi : Eliminate.Inv lex J st) (hnt : step lex st ≠ none)
    (hL : st.basis.length < L)
    (hv : ∀ f ∈ st.polys, f.support ⊆ V)
    (hU : ∀ a ⊆ V, ∀ b ⊆ V, sCand lex a b ⊆ U ∧ rCand lex a b ⊆ U)
    {b : RHS s} {reg : Fin (nRegs U L D) → Fraction}
    (hr : RepState st reg)
    {post : (Fin (nRegs U L D) → Fraction) → Prop}
    {cont : Abstract n → RatProg s (nRegs U L D)}
    (hn : ∀ t, step lex st = some t → ∀ reg', RepState t reg' →
      Ensures b reg' post (cont (t.map support))) :
    Ensures b reg post (elimBody (st.map support) cont) := by
  obtain ⟨B, Q, phase⟩ := st
  have hB : ∀ k (hk : k < B.length), B[k].support ⊆ V :=
    fun k hk => hv _ (List.mem_append_left _ (List.getElem_mem hk))
  have hne : ∀ k (hk : k < B.length), B[k] ≠ 0 :=
    fun k hk => hi.light.1 _ (List.getElem_mem hk)
  change B.length < L at hL
  cases phase with
  | idle =>
    cases Q with
    | nil => exact (hnt rfl).elim
    | cons ij q =>
      obtain ⟨i, j⟩ := ij
      have hij := hi.queue (i,j) List.mem_cons_self
      have hj : j < B.length := hij.2
      have hk : i < B.length := lt_trans hij.1 hj
      obtain ⟨hs, hr'⟩ := sPolyProg_state b hr hk hj (hne i hk) (hne j hj)
        (hU _ (hB i hk) _ (hB j hj)).1
      simp only [State.map, Phase.map, elimBody, getD_support,
        List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
      refine ensures_seq hs ?_
      have hslot := hr'.2.2.1
      with_reducible_and_instances refine ensures_branch (U := U) (L := L) (D := D) (slot := pReg) (p := lex.sPolynomial B[i] B[j]) (cont := fun P => cont ⟨B.map support, q, .div i j P ∅⟩) hslot (support_sPolynomial_subset lex B[i] B[j]) ?_
      have hstep : step lex ⟨B, (i,j)::q, .idle⟩ =
          some ⟨B, q, .div i j (lex.sPolynomial B[i] B[j]) 0⟩ := by
        simp only [step, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
      simpa only [State.map, Phase.map, support_zero] using hn _ hstep _ hr'
  | div i j p r =>
    by_cases hp : p = 0
    · subst p
      by_cases hz : r = 0
      · subst r
        have hstep : step lex (⟨B,Q,.div i j 0 0⟩ : Concrete n) =
            some ⟨B,Q,.idle⟩ := by simp [step]
        simpa only [State.map, Phase.map, elimBody, support_zero, ite_true] using
          hn _ hstep reg ⟨hr.1, hr.2.1, trivial⟩
      · have hdr : adeg lex r.support ∈ U := hr.2.2.2.1 (lex.degree_mem_support hz)
        have hguard : ∀ g ∈ B.map support, ¬ adeg lex g ≤ adeg lex r.support := by
          rw [List.forall_mem_map]
          exact hi.light.2 _ (lex.degree_mem_support hz)
        have hsr : r.support ≠ ∅ := by simpa [support_eq_empty] using hz
        obtain ⟨hs, hr'⟩ := appendBasis_state b ⟨_, hdr⟩ hr rfl hz hL
        simp only [State.map, Phase.map, elimBody, support_zero, ite_true, hsr, ite_false,
          List.length_map, dite_eq_left (And.intro hguard (And.intro hL hdr))]
        refine ensures_seq hs ?_
        have hstep : step lex ⟨B,Q,.div i j 0 r⟩ =
            some ⟨B ++ [Eliminate.normalize lex r], Q ++ pairs B.length, .idle⟩ := by
          simp [step, hz]
        simpa only [State.map, Phase.map, List.map_append, List.map_cons, List.map_nil,
          support_normalize lex hz] using hn _ hstep _ hr'
    · have hsp : p.support ≠ ∅ := by simpa [support_eq_empty] using hp
      have hdp : adeg lex p.support ∈ U := hr.2.2.1.1 (lex.degree_mem_support hp)
      let test := fun g : MvPolynomial (Fin (n + 1)) ℚ => decide (lex.degree g ≤ lex.degree p)
      have ht : (B.map support).findIdx? (fun g => decide (adeg lex g ≤ adeg lex p.support)) =
          B.findIdx? test := by rw [List.findIdx?_map]; rfl
      simp only [State.map, Phase.map, elimBody, hsp, ite_false, ht]
      cases hf : B.findIdx? test with
      | none =>
        have hfind : B.find? test = none := by rw [List.find?_eq_bind_findIdx?_getElem?, hf]; rfl
        have hstep : step lex ⟨B,Q,.div i j p r⟩ =
            some ⟨B,Q,.div i j (p - lex.leadingTerm p) (r + lex.leadingTerm p)⟩ := by
          unfold test at hfind
          simp [step, hp, hfind]
        obtain ⟨hs, hr'⟩ := moveLeadProg_state b ⟨_, hdp⟩ hr rfl
        simp only [dite_eq_left hdp]
        refine ensures_seq hs ?_
        have hc : (r + lex.leadingTerm p).support ⊆ insert (adeg lex p.support) r.support := by
          intro x hx
          have h := support_add_leadingTerm_subset lex p r hx
          simp only [Finset.mem_insert, degree_eq_adeg] at h ⊢
          exact h
        have hslot := hr'.2.2.2
        with_reducible_and_instances refine ensures_branch (U := U) (L := L) (D := D) (slot := rReg) (p := r + lex.leadingTerm p) hslot hc ?_
        have he : (p - lex.leadingTerm p).support = p.support.erase (adeg lex p.support) := by
          rw [support_sub_leadingTerm]
          ext x
          simp only [Finset.mem_erase, degree_eq_adeg]
        simpa only [State.map, Phase.map, he] using hn _ hstep _ hr'
      | some k =>
        obtain ⟨hk, htest, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        have hle : lex.degree B[k] ≤ lex.degree p := of_decide_eq_true htest
        have hfind : B.find? test = some B[k] := by
          rw [List.find?_eq_bind_findIdx?_getElem?, hf, Option.bind_some, List.getElem?_eq_getElem hk]
        have hstep : step lex ⟨B,Q,.div i j p r⟩ =
            some ⟨B,Q,.div i j (reduceBy lex p B[k]) r⟩ := by
          unfold test at hfind
          simp [step, hp, hfind]
        have hkl := lt_trans hk hL
        have hdg : adeg lex B[k].support ∈ U :=
          (hr.2.1 ⟨k,hkl⟩ hk).1 (lex.degree_mem_support (hne k hk))
        have hpv : p.support ⊆ V := hv p (by simp [State.polys])
        obtain ⟨hs, hr'⟩ := reduceByProg_state ⟨k,hkl⟩ b ⟨_,hdp⟩ ⟨_,hdg⟩ hr hk rfl rfl
          (hne k hk) hle (hU _ hpv _ (hB k hk)).2
        have hok : k < B.length ∧ k < L ∧ adeg lex p.support ∈ U ∧ adeg lex B[k].support ∈ U :=
          ⟨hk,hkl,hdp,hdg⟩
        simp only [List.length_map, getD_support, List.getD_eq_getElem _ _ hk, dite_eq_left hok]
        refine ensures_seq hs ?_
        have hslot := hr'.2.2.1
        with_reducible_and_instances refine ensures_branch (U := U) (L := L) (D := D) (slot := pReg) (p := reduceBy lex p B[k]) hslot (support_reduceBy_subset lex (hne k hk) hle) ?_
        exact hn _ hstep _ hr'

/-- Execute the compiler from a represented initial basis up to the EXT-15 eliminant. -/
theorem elimFrom_spec {V : Finset (Fin (n + 1) →₀ ℕ)}
    (gens : List (MvPolynomial (Fin (n + 1)) ℚ))
    (hne : eliminant (Fin.last n) gens ≠ 0)
    (hU : ∀ a ⊆ V, ∀ c ⊆ V, sCand lex a c ⊆ U ∧ rCand lex a c ⊆ U)
    (hlayout : ∀ a ∈ reach (anext_wf lex) ((initial lex gens).map support),
      a.basis.length < L ∧ ∀ t ∈ a.polys, t ⊆ V)
    (b : RHS s) (reg : Fin (nRegs U L D) → Fraction)
    (hr : RepState (initial lex gens) reg) :
    let c : RatProg s (nRegs U L D) := elimFrom ((initial lex gens).map support)
    RatProg.Safe c b reg ∧ ∀ d : Fin (D + 1),
      (RatProg.eval c b reg (outReg d)).value = (eliminant (Fin.last n) gens).coeff d.val := by
  let post := fun t : Fin (nRegs U L D) → Fraction => ∀ d : Fin (D + 1),
    (t (outReg d)).value = (eliminant (Fin.last n) gens).coeff d.val
  suffices run : ∀ m (st : Concrete n),
      (advance lex)^[m] st = final lex gens →
      Eliminate.Inv lex (Ideal.span {x | x ∈ gens}) st →
      reach (anext_wf lex) (st.map support) ⊆ reach (anext_wf lex) ((initial lex gens).map support) →
      ∀ t, RepState (U := U) (L := L) (D := D) st t →
        Ensures b t post (elimFrom (st.map support)) by
    exact run (height (anext_wf lex) (absInit (gens.map support))) _ rfl
      (inv_initial gens) (Finset.Subset.refl _) reg hr
  intro m
  induction m with
  | zero =>
    intro st he _ _ t ht
    change st = final lex gens at he
    subst st
    obtain ⟨hp,hq⟩ := step_eq_none (step_final lex gens)
    rw [elimFrom_eq]
    simpa only [elimBody, State.map, hp, hq, Phase.map] using
      (show Ensures b t post (extractElimProg ((final lex gens).map support)) from
        extractElimProg_spec gens hne b t ht)
  | succ m ih =>
    intro st he hi hreach t ht
    rw [Function.iterate_succ_apply] at he
    by_cases hstop : step lex st = none
    · rw [advance_of_none lex hstop] at he
      exact ih st he hi hreach t ht
    obtain ⟨hl,hv⟩ := hlayout _ (hreach (mem_reach_self _ _))
    rw [elimFrom_eq]
    apply elimBody_step hi hstop (by simpa [State.map] using hl) _ hU ht
    · intro u hu t' ht'
      have ha := (light_step lex hi.light hu).2
      rw [ite_eq_left ha]
      have hadv : advance lex st = u := by simp [advance, hu]
      rw [hadv] at he
      exact ih u he (inv_step hi hu) (Finset.Subset.trans (reach_subset (anext_wf lex) ha) hreach) t' ht'
    · intro f hf
      apply hv
      rw [State.polys_map]
      exact List.mem_map_of_mem hf

/-- The same layout works for every specialization. Once the initial supports
are known, program selection uses only those supports, not coefficient values. -/
theorem uniform_elimFrom (k : ℕ) (S : Finset (Fin (n + 1) →₀ ℕ)) :
    ∃ (U : Finset (Fin (n + 1) →₀ ℕ)) (L : ℕ), S ⊆ U ∧ k < L ∧
      ∀ (gens : List (MvPolynomial (Fin (n + 1)) ℚ)), gens.length ≤ k →
        (∀ f ∈ gens, f.support ⊆ S) → eliminant (Fin.last n) gens ≠ 0 →
        ∀ (s D : ℕ) (b : RHS s) (reg : Fin (nRegs U L D) → Fraction),
          RepState (initial lex gens) reg →
          let c : RatProg s (nRegs U L D) := elimFrom (absInit (gens.map support))
          RatProg.Safe c b reg ∧ ∀ d : Fin (D + 1),
            (RatProg.eval c b reg (outReg d)).value =
              (eliminant (Fin.last n) gens).coeff d.val := by
  obtain ⟨V, W, M, hS, hV, hc, ht⟩ := exists_uniform_layout k S
  refine ⟨W, max (k + 1) M, Finset.Subset.trans hS hV,
    lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _), ?_⟩
  intro gens hk hg hne s D b reg hr
  have h := elimFrom_spec gens hne hc (fun a ha => by
    obtain ⟨hl, hv⟩ := ht gens hk hg a ha
    exact ⟨lt_of_lt_of_le hl (le_max_right _ _), hv⟩) b reg hr
  simpa only [initial_map] using h

/-- A generator loader may use work registers, but preserves all basis slots. -/
def Loads (b : RHS s) (c : RatProg s (nRegs U L D))
    (f : MvPolynomial (Fin (n + 1)) ℚ) : Prop :=
  ∀ reg, RatProg.Safe c b reg ∧ RepPoly pReg f (RatProg.eval c b reg) ∧
    ∀ i e, RatProg.eval c b reg (basisReg i e) = reg (basisReg i e)

def Ready (B : List (MvPolynomial (Fin (n + 1)) ℚ))
    (reg : Fin (nRegs U L D) → Fraction) : Prop :=
  RepState ⟨B, initQueue B.length, .idle⟩ reg

theorem load_preserves {b : RHS s} {c : RatProg s (nRegs U L D)}
    {f : MvPolynomial (Fin (n + 1)) ℚ} (hc : Loads b c f)
    {B : List (MvPolynomial (Fin (n + 1)) ℚ)} {reg : Fin (nRegs U L D) → Fraction}
    (hr : Ready B reg) : Ready B (RatProg.eval c b reg) := by
  refine ⟨hr.1, ?_, trivial⟩
  intro i hi
  have h := hr.2.1 i hi
  exact ⟨h.1, fun x => by rw [(hc reg).2.2, h.2]⟩

theorem ready_append {B : List (MvPolynomial (Fin (n + 1)) ℚ)}
    {reg : Fin (nRegs U L D) → Fraction} (hr : Ready B reg)
    {f : MvPolynomial (Fin (n + 1)) ℚ} (hf : RepPoly pReg f reg) (hn : f ≠ 0)
    (hk : B.length < L) (d : U) (hd : d.val = lex.degree f) (b : RHS s) :
    let c : RatProg s (nRegs U L D) :=
      normalizePolyProg pReg (basisReg ⟨B.length, hk⟩) d
    RatProg.Safe c b reg ∧ Ready (B ++ [Eliminate.normalize lex f]) (RatProg.eval c b reg) := by
  let k : Fin L := ⟨B.length, hk⟩
  obtain ⟨hs, hv, ho⟩ := normalizePolyProg_spec (dst := basisReg k)
    (fun _ _ h => (basisReg_inj h).2) (fun x y => ne_of_gt (basis_lt_p k y x)) hf hd hn b
  refine ⟨hs, ?_, ?_, trivial⟩
  · simpa using hk
  · intro a h
    change a.val < (B ++ [Eliminate.normalize lex f]).length at h
    change RepPoly (basisReg a) ((B ++ [Eliminate.normalize lex f])[a.val]) _
    by_cases ha : a.val < B.length
    · rw [List.getElem_append_left ha]
      have hprev := hr.2.1 a ha
      refine ⟨hprev.1, fun x => ?_⟩
      have hne : k ≠ a := fun he => (Nat.ne_of_lt ha) (congrArg Fin.val he.symm)
      rw [ho _ (fun y he => hne (basisReg_inj he).1), hprev.2]
    · simp only [List.length_append, List.length_singleton] at h
      have he : a = k := Fin.ext (show a.val = B.length by omega)
      subst a
      rw [List.getElem_append_right (show B.length ≤ k.val from le_rfl)]
      simpa [k] using hv

/-- Scan each loaded generator, skip zero entries and pack nonzero entries in order. -/
def initElim : List (RatProg s (nRegs U L D)) → List (Finset (Fin (n + 1) →₀ ℕ)) →
    RatProg s (nRegs U L D)
  | [], A => elimFrom ⟨A, initQueue A.length, .idle⟩
  | c :: cs, A =>
    .seq c (branchSupport pReg (candidates U U) ∅ fun P =>
      if P = ∅ then initElim cs A
      else if h : A.length < L ∧ adeg lex P ∈ U then
        .seq (normalizePolyProg pReg (basisReg ⟨A.length, h.1⟩) ⟨_, h.2⟩)
          (initElim cs (A ++ [P]))
      else .skip)

theorem initElim_spec {b : RHS s} {cs : List (RatProg s (nRegs U L D))}
    {gens : List (MvPolynomial (Fin (n + 1)) ℚ)} (hc : List.Forall₂ (Loads b) cs gens)
    {B : List (MvPolynomial (Fin (n + 1)) ℚ)} {reg : Fin (nRegs U L D) → Fraction}
    (hr : Ready B reg) (hk : B.length + gens.length ≤ L)
    {post : (Fin (nRegs U L D) → Fraction) → Prop}
    (hend : ∀ t, Ready (B ++ (initial lex gens).basis) t →
      Ensures b t post (elimFrom ⟨(B ++ (initial lex gens).basis).map support,
        initQueue (B ++ (initial lex gens).basis).length, .idle⟩)) :
    Ensures b reg post (initElim cs (B.map support)) := by
  induction hc generalizing B reg with
  | nil =>
    simp only [initial, List.filter_nil, List.map_nil, List.append_nil] at hend
    simpa only [initElim, List.length_map] using hend reg hr
  | @cons c f cs fs hload _ ih =>
    obtain ⟨hs, hf, _⟩ := hload reg
    have hready := load_preserves hload hr
    rw [initElim]
    refine ensures_seq hs ?_
    have hsup : f.support ⊆ U := hf.1
    with_reducible_and_instances refine ensures_branch (slot := pReg) (p := f) hf hsup ?_
    simp only [List.length_cons] at hk
    by_cases hz : f = 0
    · subst f
      rw [support_zero, ite_eq_left (by rfl)]
      apply ih hready (by omega)
      simpa [initial] using hend
    · have hn : f.support ≠ ∅ := by simpa [support_eq_empty] using hz
      have hlen : B.length < L := by omega
      have hd : adeg lex f.support ∈ U := hsup (lex.degree_mem_support hz)
      obtain ⟨hs', hr'⟩ := ready_append hready hf hz hlen ⟨_, hd⟩ rfl b
      simp only [ite_eq_right hn, List.length_map, dite_eq_left (And.intro hlen hd)]
      refine ensures_seq hs' ?_
      have hm : (B ++ [Eliminate.normalize lex f]).map support = B.map support ++ [f.support] := by
        simp [support_normalize lex hz]
      rw [← hm]
      apply ih hr' (by simp; omega)
      simpa [initial, hz, List.append_assoc] using hend

/-- A fixed list of loaders suffices even when the support changes with the input. -/
theorem uniform_initElim (k : ℕ) (S : Finset (Fin (n + 1) →₀ ℕ)) :
    ∃ (U : Finset (Fin (n + 1) →₀ ℕ)) (L : ℕ), S ⊆ U ∧ k < L ∧
      ∀ (gens : List (MvPolynomial (Fin (n + 1)) ℚ)), gens.length ≤ k →
        (∀ f ∈ gens, f.support ⊆ S) → eliminant (Fin.last n) gens ≠ 0 →
        ∀ (s D : ℕ) (b : RHS s) (cs : List (RatProg s (nRegs U L D))),
          List.Forall₂ (Loads b) cs gens → ∀ reg,
          RatProg.Safe (initElim cs []) b reg ∧ ∀ d : Fin (D + 1),
            (RatProg.eval (initElim cs []) b reg (outReg d)).value =
              (eliminant (Fin.last n) gens).coeff d.val := by
  obtain ⟨W, M, hS, hM, h⟩ := uniform_elimFrom k S
  refine ⟨W, M, hS, hM, ?_⟩
  intro gens hk hg hne s D b cs hc reg
  let post := fun t : Fin (nRegs W M D) → Fraction => ∀ d : Fin (D + 1),
    (t (outReg d)).value = (eliminant (Fin.last n) gens).coeff d.val
  have h0 : Ready [] reg := ⟨Nat.zero_le _, fun _ hi => False.elim (Nat.not_lt_zero _ hi), trivial⟩
  refine initElim_spec (post := post) hc h0 (by simp; omega) ?_
  intro t ht
  rw [List.nil_append] at ht ⊢
  have hf := h gens hk hg hne s D b t ht
  rw [← initial_map] at hf
  exact hf

/-- A constant polynomial with an optional right-hand-side entry subtracted. -/
structure Generator (s n : ℕ) where
  fixed : MvPolynomial (Fin (n + 1)) ℚ
  row : Option (Fin s)

def Generator.eval (g : Generator s n) (b : RHS s) :=
  match g.row with
  | none => g.fixed
  | some i => g.fixed - MvPolynomial.C (b i : ℚ)

def loadTerm (g : Generator s n) (e : U) : RatProg s (nRegs U L D) :=
  .seq (.loadConst (pReg e) (fracOfRat (g.fixed.coeff e.1)))
    (match g.row with
     | none => .skip
     | some i => if e.1 = 0 then
        .seq (.loadInput (rReg e) i) (.sub (pReg e) (rReg e) (pReg e))
       else .skip)

theorem loadTerm_spec (g : Generator s n) (e : U) (b : RHS s)
    (reg : Fin (nRegs U L D) → Fraction) :
    let c : RatProg s (nRegs U L D) := loadTerm g e
    RatProg.Safe c b reg ∧ (RatProg.eval c b reg (pReg e)).value = (g.eval b).coeff e.1 ∧
    ∀ k, k ≠ pReg e → k ≠ rReg e → RatProg.eval c b reg k = reg k := by
  cases h : g.row with
  | none =>
    simp only [loadTerm, Generator.eval, h, RatProg.Safe, RatProg.eval, Function.update_self,
      fracOfRat_value]
    exact ⟨⟨trivial,trivial⟩, trivial, fun k hk _ => Function.update_of_ne hk _ _⟩
  | some i =>
    by_cases hz : e.val = 0
    · simp only [loadTerm, Generator.eval, h, ite_eq_left hz, RatProg.Safe, RatProg.eval,
        Function.update_self, Function.update_of_ne (ne_of_lt (p_lt_r (L := L) (D := D) e e)),
        Fraction.sub_value, fracOfRat_value, fracOfInt_value, coeff_sub]
      refine ⟨⟨trivial,trivial,trivial⟩, ?_, fun k hk hr => ?_⟩
      · rw [coeff_C, ite_eq_left hz.symm]
      · simp only [Function.update_of_ne hk, Function.update_of_ne hr]
    · simp only [loadTerm, Generator.eval, h, ite_eq_right hz, RatProg.Safe, RatProg.eval,
        Function.update_self, fracOfRat_value, coeff_sub]
      refine ⟨⟨trivial,trivial⟩, ?_, fun k hk _ => Function.update_of_ne hk _ _⟩
      rw [coeff_C, ite_eq_right (Ne.symm hz), sub_zero]

def loadGenerator (g : Generator s n) : RatProg s (nRegs U L D) :=
  RatProg.seqList (U.attach.toList.map (loadTerm g))

theorem loadGenerator_spec (g : Generator s n) (b : RHS s) (hsup : (g.eval b).support ⊆ U) :
    Loads b (loadGenerator (U := U) (L := L) (D := D) g) (g.eval b) := by
  suffices aux : ∀ (es : List U) (reg : Fin (nRegs U L D) → Fraction),
      let c : RatProg s (nRegs U L D) := RatProg.seqList (es.map (loadTerm g))
      RatProg.Safe c b reg ∧
      (∀ e ∈ es, (RatProg.eval c b reg (pReg e)).value = (g.eval b).coeff e.1) ∧
      ∀ k, (∀ e ∈ es, pReg e ≠ k) → (∀ e, rReg e ≠ k) → RatProg.eval c b reg k = reg k by
    intro reg
    obtain ⟨hs,hv,ho⟩ := aux U.attach.toList reg
    exact ⟨hs, ⟨hsup, fun e => hv e (Finset.mem_toList.mpr (Finset.mem_attach _ _))⟩,
      fun i x => ho _ (fun e _ => ne_of_gt (basis_lt_p i x e))
        (fun e => ne_of_gt ((basis_lt_p i x e).trans (p_lt_r e e)))⟩
  intro es
  induction es with
  | nil => intro reg; simp
  | cons e es ih =>
    intro reg
    obtain ⟨hs,hv,ho⟩ := loadTerm_spec g e b reg
    obtain ⟨hs',hv',ho'⟩ := ih (RatProg.eval (loadTerm g e) b reg)
    simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.safe_seqList_cons]
    refine ⟨⟨hs, hs'⟩, fun x hx => ?_, fun k hk hr => ?_⟩
    · rcases List.mem_cons.mp hx with he | hmem
      · subst x
        by_cases hmem : e ∈ es
        · exact hv' e hmem
        rw [ho' (pReg e) (fun y hy heq => hmem (pReg_inj heq ▸ hy))
          (fun y => ne_of_gt (p_lt_r e y))]
        exact hv
      · exact hv' x hmem
    · rw [ho' k (fun y hy => hk y (List.mem_cons_of_mem _ hy)) hr]
      exact ho k (Ne.symm (hk e (List.mem_cons_self ..))) (Ne.symm (hr e))

theorem loaders_spec (gs : List (Generator s n)) (b : RHS s)
    (hs : ∀ f ∈ gs.map (fun g => g.eval b), f.support ⊆ U) :
    List.Forall₂ (Loads b) (gs.map (loadGenerator (U := U) (L := L) (D := D)))
      (gs.map fun g => g.eval b) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    rw [List.map_cons] at hs
    exact .cons (loadGenerator_spec g b (hs _ List.mem_cons_self))
      (ih fun f hf => hs f (List.mem_cons_of_mem _ hf))

open FitSystem Triangulation Circuits

variable {m : ℕ} {A : Model s m} {I : Finset (Fin m)}

def augGenerator (B : FitSystem.Basis A I) (w : RatWeights m) (i p : Fin (I.card + 1)) :
    Generator s I.card :=
  ⟨rename (Equiv.swap i (Fin.last I.card)) (B.aug w (fun _ => 0) p),
    Fin.snoc (fun j =>
      match (splitEquiv A I).symm j with
      | .inl k => some (B.rows k)
      | .inr _ => none) none p⟩

theorem augGenerator_eval (B : FitSystem.Basis A I) (w : RatWeights m)
    (i p : Fin (I.card + 1)) (b : RHS s) :
    (augGenerator B w i p).eval b =
      rename (Equiv.swap i (Fin.last I.card)) (B.aug w b p) := by
  refine Fin.lastCases ?_ (fun j => ?_) p
  · simp [Generator.eval, augGenerator]
  · simp only [Generator.eval, augGenerator, Fin.snoc_castSucc, FitSystem.Basis.aug_castSucc,
      FitSystem.Basis.eqs]
    cases h : (splitEquiv A I).symm j with
    | inl k => simp [FitSystem.Basis.linEq]
    | inr l => rfl

theorem augGenerators_eval (B : FitSystem.Basis A I) (w : RatWeights m)
    (i : Fin (I.card + 1)) (b : RHS s) :
    (List.ofFn (augGenerator B w i)).map (fun g => g.eval b) =
      (B.augList w b).map (rename (Equiv.swap i (Fin.last I.card))) := by
  simp only [FitSystem.Basis.augList, List.map_ofFn]
  congr 1
  funext p
  exact augGenerator_eval B w i p b

/-- The rational eliminant for a fixed coordinate is computed by a single program. -/
theorem fitEliminant_program (B : FitSystem.Basis A I) (w : RatWeights m)
    (i : Fin (I.card + 1)) :
    ∃ (D R : ℕ) (prog : RatProg s R) (out : Fin (D + 1) → Fin R),
      ∀ b : RHS s, let P := eliminantAt i (B.augList w b)
        P ≠ 0 ∧ P.natDegree ≤ D ∧ ∀ reg, RatProg.Safe prog b reg ∧
          ∀ d : Fin (D + 1), (RatProg.eval prog b reg (out d)).value = P.coeff d.val := by
  let S := (B.augSupport w).image (Finsupp.mapDomain (Equiv.swap i (Fin.last I.card)))
  obtain ⟨W, M, hW, _, hrun⟩ := uniform_initElim (I.card + 1) S
  obtain ⟨_, N, hdeg⟩ := exists_uniform_eliminantAt (I.card + 1) (B.augSupport w)
  let gs := List.ofFn (augGenerator B w i)
  let cs := gs.map (loadGenerator (U := W) (L := M) (D := N))
  refine ⟨N, nRegs W M N, initElim cs [], outReg, fun b => ?_⟩
  have hJ := B.exists_univariate_mem_augIdeal w b i
  have hn := eliminantAt_ne_zero hJ
  have hk := (B.augList_length w b).le
  have hs : ∀ g ∈ B.augList w b, g.support ⊆ B.augSupport w :=
    fun _ hg => B.augList_support_subset w b hg
  refine ⟨hn, (hdeg ℚ _ hk hs i).2 hJ, ?_⟩
  let fs := (B.augList w b).map (rename (Equiv.swap i (Fin.last I.card)))
  have hfs : ∀ f ∈ fs, f.support ⊆ S := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact support_rename_swap_subset i (hs g hg)
  have he : gs.map (fun g => g.eval b) = fs := augGenerators_eval B w i b
  have hl : List.Forall₂ (Loads b) cs fs := by
    rw [← he]
    exact loaders_spec gs b (fun f hf => Finset.Subset.trans (hfs f (he ▸ hf)) hW)
  exact hrun fs (by simp [fs, B.augList_length]) hfs hn s N b cs hl

theorem fitEliminant_root (B : FitSystem.Basis A I) (w : RatWeights m)
    (j : Fin I.card) {b : RHS s} {F : Face A b} (hI : F.I = I) (f : Fit F w.toReal) :
    let P := eliminantAt j.castSucc (B.augList w b)
    0 < P.natDegree ∧ Polynomial.aeval (f.a (listed I j)) P = 0 := by
  have hJ := B.exists_univariate_mem_augIdeal w b j.castSucc
  have hz : ∀ g ∈ B.augList w b, aeval (B.fitLift w hI f) g = 0 :=
    fun _ hg => B.fitLift_solves_list hI f hg
  refine ⟨natDegree_eliminantAt_pos hJ hz, ?_⟩
  simpa only [B.fitLift_castSucc] using aeval_eliminantAt hJ hz

/-- Machine cost and unreduced rational output lengths before square-free reduction. -/
theorem fitEliminant_cost (B : FitSystem.Basis A I) (w : RatWeights m)
    (j : Fin I.card) :
    ∃ (D R C : ℕ) (cmd : Cmd) (out : Fin (D + 1) → Fin R) (budget : Budget),
      ∀ b : RHS s,
        let P := eliminantAt j.castSucc (B.augList w b)
        P ≠ 0 ∧ P.natDegree ≤ D ∧
        ∃ (T : ℕ) (reg : Fin R → Fraction), (T : ℝ) ≤ budget.soft (inputLength b) ∧
          Cmd.Runs cmd (load b) T (RatProg.storeOf s R b reg) ∧
          ∀ d : Fin (D + 1), (reg (out d)).value = P.coeff d.val ∧
            (reg (out d)).bits ≤ C * inputLength b := by
  obtain ⟨N, R, prog, out, hp⟩ := fitEliminant_program B w j.castSucc
  obtain ⟨C, hc⟩ := RatProg.output_bits_linear prog
  obtain ⟨budget, hb⟩ := RatProg.fullCmd_soft (P := fun b => 1 ≤ inputLength b) prog
    (fun _ h => h) (fun b _ => ((hp b).2.2 _).1)
  refine ⟨N, R, C, RatProg.fullCmd prog, out, budget, fun b => ?_⟩
  have h : 1 ≤ inputLength b := by
    have hlen := intBits_len_le_inputLength b A.total
    rw [length_intBits] at hlen
    omega
  obtain ⟨T, ht, hr⟩ := hb b h
  exact ⟨(hp b).1, (hp b).2.1, T, RatProg.eval prog b (fun _ => fracZero), ht, hr,
    fun d => ⟨((hp b).2.2 _).2 d, hc b h _⟩⟩

end Layout

end
end ElimProg

namespace Clearing

noncomputable section
open Polynomial
variable {s R D : ℕ}

def src (D : ℕ) (i : Fin R) : Fin (R + D + 2) := ⟨i, by omega⟩
def dst (R : ℕ) (i : Fin (D + 1)) : Fin (R + D + 2) := ⟨R + i.val, by omega⟩
def tmp (R D : ℕ) : Fin (R + D + 2) := ⟨R + D + 1, by omega⟩

theorem src_inj : Function.Injective (src (R := R) D) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val (n := R + D + 2)) h)
theorem dst_inj : Function.Injective (dst (D := D) R) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem src_dst (i : Fin R) (j : Fin (D + 1)) : src D i ≠ dst R j := by
  intro h
  have : i.val = R + j.val := congrArg Fin.val h
  omega
theorem src_tmp (i : Fin R) : src D i ≠ tmp R D := by
  intro h
  have : i.val = R + D + 1 := congrArg Fin.val h
  omega
theorem dst_tmp (j : Fin (D + 1)) : dst R j ≠ tmp R D := by
  intro h
  have : R + j.val = R + D + 1 := congrArg Fin.val h
  omega

/-- Multiply an integer numerator by denominators of the other coefficients. -/
def accumulate (out : Fin (D + 1) → Fin R) (j : Fin (D + 1)) :
    List (Fin (D + 1)) → RatProg s (R + D + 2)
  | [] => .skip
  | i :: is => .seq (accumulate out j is)
    (.seq (.loadDen (src D (out i)) (tmp R D)) (.mul (tmp R D) (dst R j) (dst R j)))

theorem accumulate_spec (out : Fin (D + 1) → Fin R) (j : Fin (D + 1))
    (is : List (Fin (D + 1))) (b : RHS s) (reg : Fin (R + D + 2) → Fraction) :
    let c : RatProg s (R + D + 2) := accumulate out j is
    RatProg.Safe c b reg ∧
      (RatProg.eval c b reg (dst R j)).num =
        (is.map fun i => ((reg (src D (out i))).den : ℤ)).prod * (reg (dst R j)).num ∧
      ∀ k, k ≠ tmp R D → k ≠ dst R j → RatProg.eval c b reg k = reg k := by
  induction is with
  | nil => simp [accumulate, RatProg.Safe, RatProg.eval]
  | cons i is ih =>
    obtain ⟨hs,hv,ho⟩ := ih
    refine ⟨⟨hs,trivial,trivial⟩, ?_, fun k ht hd => ?_⟩
    · simp only [accumulate, RatProg.eval, Function.update_self,
        Function.update_of_ne (dst_tmp (R := R) j), Fraction.mul, fracOfInt,
        ho _ (src_tmp (out i)) (src_dst (out i) j), hv, List.map_cons, List.prod_cons, mul_assoc]
    · simp only [accumulate, RatProg.eval, Function.update_of_ne hd, Function.update_of_ne ht,
        ho k ht hd]

def numerator (v : Fin (D + 1) → Fraction) (j : Fin (D + 1)) : ℤ :=
  (∏ i ∈ Finset.univ.erase j, ((v i).den : ℤ)) * (v j).num

def clearOne (out : Fin (D + 1) → Fin R) (j : Fin (D + 1)) : RatProg s (R + D + 2) :=
  .seq (.loadNum (src D (out j)) (dst R j)) (accumulate out j (Finset.univ.erase j).toList)

theorem clearOne_spec (out : Fin (D + 1) → Fin R) (j : Fin (D + 1))
    (b : RHS s) (reg : Fin (R + D + 2) → Fraction) :
    let c : RatProg s (R + D + 2) := clearOne out j
    RatProg.Safe c b reg ∧
      (RatProg.eval c b reg (dst R j)).num = numerator (fun i => reg (src D (out i))) j ∧
      ∀ k, k ≠ tmp R D → k ≠ dst R j → RatProg.eval c b reg k = reg k := by
  obtain ⟨hs,hv,ho⟩ := accumulate_spec out j (Finset.univ.erase j).toList b
    (Function.update reg (dst R j) (fracOfInt (reg (src D (out j))).num))
  refine ⟨⟨trivial, hs⟩, ?_, fun k ht hd => ?_⟩
  · simp only [clearOne, RatProg.eval]
    rw [hv]
    simp only [Function.update_self, Function.update_of_ne (src_dst _ j), fracOfInt,
      Finset.prod_map_toList, numerator]
  · simp only [clearOne, RatProg.eval, ho k ht hd, Function.update_of_ne hd]

theorem clearList_spec (out : Fin (D + 1) → Fin R) (js : List (Fin (D + 1)))
    (b : RHS s) (reg : Fin (R + D + 2) → Fraction) :
    let c : RatProg s (R + D + 2) := RatProg.seqList (js.map (clearOne out))
    RatProg.Safe c b reg ∧
      (∀ j ∈ js, (RatProg.eval c b reg (dst R j)).num = numerator (fun i => reg (src D (out i))) j) ∧
      ∀ k, k ≠ tmp R D → (∀ j ∈ js, dst R j ≠ k) → RatProg.eval c b reg k = reg k := by
  induction js generalizing reg with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hs,hv,ho⟩ := clearOne_spec out j b reg
    obtain ⟨hs',hv',ho'⟩ := ih (RatProg.eval (clearOne out j) b reg)
    have he : (fun i => RatProg.eval (clearOne out j) b reg (src D (out i))) =
        (fun i => reg (src D (out i))) :=
      funext fun i => ho _ (src_tmp _) (src_dst _ _)
    rw [he] at hv'
    simp only [List.map_cons, RatProg.eval_seqList_cons, RatProg.safe_seqList_cons]
    refine ⟨⟨hs,hs'⟩, fun x hx => ?_, fun k ht hd => ?_⟩
    · rcases List.mem_cons.mp hx with heq | hm
      · subst x
        by_cases hm : j ∈ js
        · exact hv' j hm
        rw [ho' (dst R j) (dst_tmp j) (fun i hi h => hm (dst_inj h ▸ hi))]
        exact hv
      · exact hv' x hm
    · rw [ho' k ht (fun i hi => hd i (List.mem_cons_of_mem _ hi))]
      exact ho k ht (Ne.symm (hd j (List.mem_cons_self ..)))

def scale (v : Fin (D + 1) → Fraction) : ℚ := ∏ i, ((v i).den : ℚ)

theorem scale_pos (v : Fin (D + 1) → Fraction) : 0 < scale v :=
  Finset.prod_pos fun i _ => by exact_mod_cast (v i).positive

theorem numerator_eq (v : Fin (D + 1) → Fraction) (j : Fin (D + 1)) :
    (numerator v j : ℚ) = scale v * (v j).value := by
  have hn : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).positive.ne'
  unfold numerator scale Fraction.value
  push_cast
  rw [← Finset.prod_erase_mul _ (fun i => ((v i).den : ℚ)) (Finset.mem_univ j),
    mul_assoc, mul_div_cancel₀ _ hn]

def integerPoly (v : Fin (D + 1) → Fraction) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (D + 1), monomial k (if h : k < D + 1 then numerator v ⟨k,h⟩ else 0)

theorem integerPoly_coeff (v : Fin (D + 1) → Fraction) (k : ℕ) :
    (integerPoly v).coeff k = if h : k < D + 1 then numerator v ⟨k,h⟩ else 0 := by
  unfold integerPoly
  rw [finsetSum_coeff]
  by_cases hk : k < D + 1
  · simp [coeff_monomial, Finsupp.single_apply, hk, Nat.le_of_lt_succ hk]
  · simp [coeff_monomial, Finsupp.single_apply, hk]

theorem integerPoly_map (v : Fin (D + 1) → Fraction) {P : Polynomial ℚ}
    (hd : P.natDegree ≤ D) (hv : ∀ j, (v j).value = P.coeff j.val) :
    (integerPoly v).map (algebraMap ℤ ℚ) = C (scale v) * P := by
  ext k
  rw [coeff_map, integerPoly_coeff, coeff_C_mul]
  split
  · rename_i h
    rw [algebraMap_int_eq, eq_intCast, numerator_eq, hv]
  · rename_i h
    rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k), mul_zero]

/-- Clearing denominators preserves square-freeness over the rational field. -/
theorem integerPoly_squarefree_iff (v : Fin (D + 1) → Fraction) {P : Polynomial ℚ}
    (hd : P.natDegree ≤ D) (hv : ∀ j, (v j).value = P.coeff j.val) :
    Squarefree ((integerPoly v).map (algebraMap ℤ ℚ)) ↔ Squarefree P := by
  rw [integerPoly_map v hd hv, mul_comm]
  exact (associated_mul_unit_left P (C (scale v))
    ((isUnit_iff_ne_zero.mpr (scale_pos v).ne').map C)).squarefree_iff

theorem integerPoly_spec (v : Fin (D + 1) → Fraction) {P : Polynomial ℚ}
    (hn : P ≠ 0) (hd : P.natDegree ≤ D) (hv : ∀ j, (v j).value = P.coeff j.val) :
    integerPoly v ≠ 0 ∧ (integerPoly v).natDegree = P.natDegree ∧
    ∀ x : ℝ, aeval x P = 0 → aeval x (integerPoly v) = 0 := by
  have hm := integerPoly_map v hd hv
  have h := (scale_pos v).ne'
  refine ⟨fun hz => ?_, ?_, fun x hx => ?_⟩
  · rw [hz, Polynomial.map_zero] at hm
    exact mul_ne_zero (C_ne_zero.mpr h) hn hm.symm
  · rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (by
      intro a b hab
      simpa using hab) (integerPoly v), hm, natDegree_C_mul h]
  · rw [← aeval_map_algebraMap ℚ, hm, map_mul, hx, mul_zero]

def compile (prog : RatProg s R) (out : Fin (D + 1) → Fin R) :
    RatProg s (R + D + 2) :=
  .seq (RatProg.embed (src D) prog)
    (RatProg.seqList ((List.finRange (D + 1)).map (clearOne out)))

theorem compile_spec (prog : RatProg s R) (out : Fin (D + 1) → Fin R)
    (b : RHS s) {P : Polynomial ℚ} (hn : P ≠ 0) (hd : P.natDegree ≤ D)
    (hp : ∀ reg, RatProg.Safe prog b reg ∧
      ∀ d, (RatProg.eval prog b reg (out d)).value = P.coeff d.val)
    (reg : Fin (R + D + 2) → Fraction) :
    RatProg.Safe (compile prog out) b reg ∧
    ∃ Q : Polynomial ℤ, Q ≠ 0 ∧ Q.natDegree = P.natDegree ∧
      (∃ a : ℚ, 0 < a ∧ Q.map (algebraMap ℤ ℚ) = C a * P) ∧
      (∀ x : ℝ, aeval x P = 0 → aeval x Q = 0) ∧
      ∀ d : Fin (D + 1), (RatProg.eval (compile prog out) b reg (dst R d)).num =
        Q.coeff d.val := by
  let t := RatProg.eval (RatProg.embed (src D) prog) b reg
  let v := fun i => t (src D (out i))
  obtain ⟨he, _, hsafe⟩ := RatProg.eval_embed_spec (src_inj (D := D)) prog b reg
  have hv : ∀ i, (v i).value = P.coeff i.val := by
    intro i
    unfold v t
    rw [he, (hp _).2]
  obtain ⟨hs,hval,_⟩ := clearList_spec out (List.finRange (D + 1)) b t
  obtain ⟨hq,hdeg,hroot⟩ := integerPoly_spec v hn hd hv
  refine ⟨⟨hsafe.mpr (hp _).1,hs⟩, integerPoly v, hq, hdeg,
    ⟨scale v, scale_pos v, integerPoly_map v hd hv⟩, hroot, fun d => ?_⟩
  rw [integerPoly_coeff, dite_eq_left d.isLt]
  exact hval d (List.mem_finRange d)

open FitSystem Triangulation Circuits Eliminate
variable {m : ℕ} {A : Model s m} {I : Finset (Fin m)}

/-- Integer output before square-free reduction. The coefficient is the signed
numerator in each designated register. -/
theorem fitInteger_cost (B : FitSystem.Basis A I) (w : RatWeights m) (j : Fin I.card) :
    ∃ (N K H : ℕ) (cmd : Cmd) (out : Fin (N + 1) → Fin K) (budget : Budget),
      ∀ b : RHS s, ∃ (Q : Polynomial ℤ) (T : ℕ) (reg : Fin K → Fraction),
        Q ≠ 0 ∧ Q.natDegree ≤ N ∧
        (∀ {F : Face A b}, F.I = I → ∀ f : Fit F w.toReal,
          0 < Q.natDegree ∧ aeval (f.a (listed I j)) Q = 0) ∧
        (T : ℝ) ≤ budget.soft (inputLength b) ∧
        Cmd.Runs cmd (load b) T (RatProg.storeOf s K b reg) ∧
        ∀ d : Fin (N + 1), (reg (out d)).num = Q.coeff d.val ∧
          (intBits (Q.coeff d.val)).length ≤ H * inputLength b := by
  obtain ⟨N, K, p, out, hp⟩ := ElimProg.fitEliminant_program B w j.castSucc
  let c := compile p out
  have h b := compile_spec p out b (hp b).1 (hp b).2.1 (hp b).2.2 (fun _ => fracZero)
  have hlen (b : RHS s) : 1 ≤ inputLength b := by
    have hl := intBits_len_le_inputLength b A.total
    rw [length_intBits] at hl
    omega
  obtain ⟨H,hH⟩ := RatProg.output_bits_linear c
  obtain ⟨budget,hb⟩ := RatProg.fullCmd_soft (P := fun _ => True) c
    (fun b _ => hlen b) (fun b _ => (h b).1)
  refine ⟨N, K + N + 2, H, RatProg.fullCmd c, dst K, budget, fun b => ?_⟩
  obtain ⟨T,ht,hc⟩ := hb b trivial
  obtain ⟨Q,hq,hd,_,hr,hval⟩ := (h b).2
  refine ⟨Q,T,RatProg.eval c b (fun _ => fracZero),hq,hd.le.trans (hp b).2.1,
    ?_,ht,hc,fun d => ⟨hval d, ?_⟩⟩
  · intro F hI f
    obtain ⟨hpos,hz⟩ := ElimProg.fitEliminant_root B w j hI f
    exact ⟨hd.symm ▸ hpos, hr _ hz⟩
  · rw [← hval d]
    exact le_trans (Nat.le_add_right _ _) (hH b (hlen b) (dst K d))

end
end Clearing

namespace SquareFreePart

noncomputable section
open Polynomial

/-- This form also covers a gcd computed up to a nonzero scalar. -/
structure Reduction (p g q : Polynomial ℚ) : Prop where
  factor : g * q = p
  divides : g ∣ derivative p
  bezout : ∃ a b : Polynomial ℚ, g = p * a + derivative p * b

theorem Reduction.multiplicity {p g q : Polynomial ℚ} (h : Reduction p g q)
    (hp : p ≠ 0) {K : Type} [Field K] [CharZero K] (x : K)
    (hx : (p.map (algebraMap ℚ K)).IsRoot x) :
    (q.map (algebraMap ℚ K)).rootMultiplicity x = 1 := by
  let φ := algebraMap ℚ K
  let P := p.map φ
  let G := g.map φ
  let Q := q.map φ
  have hP : P ≠ 0 := (Polynomial.map_ne_zero hp)
  have hfac : G * Q = P := by
    unfold G Q P
    rw [← Polynomial.map_mul, h.factor]
  have hne : G * Q ≠ 0 := hfac.symm ▸ hP
  have hG : G ≠ 0 := left_ne_zero_of_mul hne
  have hd : P.derivative ≠ 0 := by
    intro hz
    have hc := eq_C_of_derivative_eq_zero hz
    have he : P.eval x = 0 := hx
    rw [hc, eval_C] at he
    exact hP (hc.trans (by rw [he, C_0]))
  have hdiv : G ∣ P.derivative := by
    obtain ⟨a, ha⟩ := h.divides
    unfold G P
    rw [derivative_map, ha, Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hb : ∃ a b, G = P * a + P.derivative * b := by
    obtain ⟨a,b,he⟩ := h.bezout
    refine ⟨a.map φ,b.map φ,?_⟩
    unfold G P
    rw [he, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, derivative_map]
  have hm : P.derivative.rootMultiplicity x = P.rootMultiplicity x - 1 :=
    derivative_rootMultiplicity_of_root hx
  have hu := rootMultiplicity_le_rootMultiplicity_of_dvd hd hdiv x
  have hl : P.rootMultiplicity x - 1 ≤ G.rootMultiplicity x := by
    rw [le_rootMultiplicity_iff hG]
    obtain ⟨a,b,he⟩ := hb
    rw [he]
    apply dvd_add
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans
        (P.pow_rootMultiplicity_dvd x)) _
    · rw [← hm]
      exact dvd_mul_of_dvd_left (P.derivative.pow_rootMultiplicity_dvd x) _
  have hpos : 0 < P.rootMultiplicity x := (rootMultiplicity_pos hP).mpr hx
  have he : P.rootMultiplicity x = G.rootMultiplicity x + Q.rootMultiplicity x :=
    hfac ▸ (rootMultiplicity_mul (x := x) hne)
  change Q.rootMultiplicity x = 1
  omega

theorem Reduction.squarefree {p g q : Polynomial ℚ} (h : Reduction p g q)
    (hp : p ≠ 0) : Squarefree q := by
  intro f hf
  by_contra hnu
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ ℂ))
    (by rw [degree_map]; exact mt isUnit_iff_degree_eq_zero.mpr hnu)
  let φ := algebraMap ℚ ℂ
  have hq : q ≠ 0 := right_ne_zero_of_mul (show g * q ≠ 0 by rw [h.factor]; exact hp)
  have hQ : q.map φ ≠ 0 := Polynomial.map_ne_zero hq
  have hd : f.map φ * f.map φ ∣ q.map φ := by
    obtain ⟨a,ha⟩ := hf
    rw [ha, Polynomial.map_mul, Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hff : f.map φ * f.map φ ≠ 0 := ne_zero_of_dvd_ne_zero hQ hd
  have hpos : 0 < (f.map φ).rootMultiplicity x :=
    (rootMultiplicity_pos (left_ne_zero_of_mul hff)).mpr hx
  have hm := rootMultiplicity_le_rootMultiplicity_of_dvd hQ hd x
  rw [rootMultiplicity_mul hff] at hm
  have hr : (q.map φ).IsRoot x := (rootMultiplicity_pos hQ).mp (by omega)
  have hrp : (p.map φ).IsRoot x := by
    rw [← h.factor, Polynomial.map_mul, IsRoot, eval_mul, hr.eq_zero, mul_zero]
  have he : (q.map φ).rootMultiplicity x = 1 := h.multiplicity hp x hrp
  omega

theorem Reduction.spec {p g q : Polynomial ℚ} (h : Reduction p g q) (hp : p ≠ 0) :
    q ≠ 0 ∧ Squarefree q ∧ q.natDegree ≤ p.natDegree ∧
    ∀ x : ℝ, aeval x p = 0 → aeval x q = 0 := by
  have hq : q ≠ 0 := right_ne_zero_of_mul (show g * q ≠ 0 by rw [h.factor]; exact hp)
  refine ⟨hq, h.squarefree hp, natDegree_le_of_dvd ⟨g, by rw [mul_comm, h.factor]⟩ hp, ?_⟩
  intro x hx
  have hr : (p.map (algebraMap ℚ ℝ)).IsRoot x := by
    rw [IsRoot, eval_map, ← aeval_def]; exact hx
  have hh := h.multiplicity hp x hr
  rw [aeval_def, ← eval_map]
  exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hh]; decide)

def part (p : Polynomial ℚ) := p / EuclideanDomain.gcd p p.derivative

theorem part_reduction (p : Polynomial ℚ) (hp : p ≠ 0) :
    Reduction p (EuclideanDomain.gcd p p.derivative) (part p) := by
  have hg := EuclideanDomain.gcd_dvd_left p p.derivative
  exact ⟨EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hp hg) hg,
    EuclideanDomain.gcd_dvd_right _ _,
    ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab _ _⟩⟩

variable {s : ℕ}

/-- A coefficient can be computed at any offset without disturbing earlier results.
The register bound is chosen before the input. -/
def Calc (P : RHS s → Prop) (f : RHS s → ℚ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ (R : ℕ) (hk : k < R), N ≤ R → ∃ c : RatProg s R,
    ∀ b, P b → ∀ reg, RatProg.Safe c b reg ∧
      (RatProg.eval c b reg ⟨k,hk⟩).value = f b ∧
      ∀ i : Fin R, i.val < k → RatProg.eval c b reg i = reg i

variable {P P' : RHS s → Prop} {f g : RHS s → ℚ}

theorem Calc.restrict (hf : Calc P f) (h : ∀ b, P' b → P b) : Calc P' f := by
  intro k
  obtain ⟨N,hn⟩ := hf k
  refine ⟨N, fun R hk hr => ?_⟩
  obtain ⟨c,hc⟩ := hn R hk hr
  exact ⟨c,fun b hb => hc b (h b hb)⟩

theorem Calc.congr (hf : Calc P f) (h : ∀ b, P b → f b = g b) : Calc P g := by
  intro k
  obtain ⟨N,hn⟩ := hf k
  refine ⟨N, fun R hk hr => ?_⟩
  obtain ⟨c,hc⟩ := hn R hk hr
  refine ⟨c, fun b hb reg => ?_⟩
  rw [← h b hb]
  exact hc b hb reg

theorem Calc.of_program {M : ℕ} (c : RatProg s M) (out : Fin M)
    (hc : ∀ b, P b → ∀ reg, RatProg.Safe c b reg ∧ (RatProg.eval c b reg out).value = f b) :
    Calc P f := by
  intro k
  refine ⟨k + M, fun R hk hr => ?_⟩
  let ι := fun i : Fin M => (⟨k + i.val, by omega⟩ : Fin R)
  have hinj : Function.Injective ι := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (show k + i.val = k + j.val from congrArg Fin.val h))
  refine ⟨.seq (RatProg.embed ι c) (.copy (ι out) ⟨k,hk⟩), fun b hb reg => ?_⟩
  obtain ⟨he, ho, hs⟩ := RatProg.eval_embed_spec hinj c b reg
  obtain ⟨h1,h2⟩ := hc b hb (reg ∘ ι)
  refine ⟨⟨hs.mpr h1,trivial⟩, ?_, fun i hi => ?_⟩
  · simp only [RatProg.eval, Function.update_self, he, h2]
  · have hne : i ≠ ⟨k,hk⟩ := ne_of_lt (Fin.lt_def.mpr hi)
    simp only [RatProg.eval, Function.update_of_ne hne]
    exact ho i (fun j => ne_of_gt (Fin.lt_def.mpr (show i.val < k + j.val by omega)))

theorem Calc.const (x : ℚ) : Calc P (fun _ => x) := by
  apply Calc.of_program (M := 1) (.loadConst 0 (fracOfRat x)) 0
  intro b hb reg
  simp [RatProg.eval, RatProg.Safe]

theorem Calc.branch (hf : Calc P f)
    (hz : Calc (fun b => P b ∧ f b = 0) g)
    (hn : Calc (fun b => P b ∧ f b ≠ 0) g) : Calc P g := by
  intro k
  obtain ⟨M,hm⟩ := hf k
  obtain ⟨N,hN⟩ := hz k
  obtain ⟨J,hJ⟩ := hn k
  refine ⟨M+N+J, fun R hk hr => ?_⟩
  obtain ⟨c,hc⟩ := hm R hk (by omega)
  obtain ⟨z,hz'⟩ := hN R hk (by omega)
  obtain ⟨a,ha⟩ := hJ R hk (by omega)
  refine ⟨.seq c (.branchZero ⟨k,hk⟩ z a), fun b hb reg => ?_⟩
  obtain ⟨hs,hv,ho⟩ := hc b hb reg
  have he : (RatProg.eval c b reg ⟨k,hk⟩).num = 0 ↔ f b = 0 := by
    rw [num_eq_zero_iff_value_eq_zero,hv]
  simp only [RatProg.Safe, RatProg.eval, he]
  by_cases h : f b = 0
  · obtain ⟨hs', hv', ho'⟩ := hz' b ⟨hb,h⟩ (RatProg.eval c b reg)
    rw [ite_eq_left h, ite_eq_left h]
    exact ⟨⟨hs,hs'⟩, hv', fun i hi => (ho' i hi).trans (ho i hi)⟩
  · obtain ⟨hs', hv', ho'⟩ := ha b ⟨hb,h⟩ (RatProg.eval c b reg)
    rw [ite_eq_right h, ite_eq_right h]
    exact ⟨⟨hs,hs'⟩, hv', fun i hi => (ho' i hi).trans (ho i hi)⟩

theorem Calc.binary (hf : Calc P f) (hg : Calc P g)
    (op : ℚ → ℚ → ℚ) (cmd : ∀ {R}, Fin R → Fin R → Fin R → RatProg s R)
    (spec : ∀ {R} (i j : Fin R) (b : RHS s), P b → ∀ reg : Fin R → Fraction,
      (reg i).value = f b → (reg j).value = g b →
      RatProg.Safe (cmd i j i) b reg ∧
      (RatProg.eval (cmd i j i) b reg i).value = op (f b) (g b) ∧
      ∀ x, x ≠ i → RatProg.eval (cmd i j i) b reg x = reg x) :
    Calc P (fun b => op (f b) (g b)) := by
  intro k
  obtain ⟨M,hm⟩ := hf k
  obtain ⟨N,hn⟩ := hg (k+1)
  refine ⟨M+N+k+2, fun R hk hr => ?_⟩
  obtain ⟨c,hc⟩ := hm R hk (by omega)
  have hk' : k+1 < R := by omega
  obtain ⟨d,hd⟩ := hn R hk' (by omega)
  let i : Fin R := ⟨k,hk⟩
  let j : Fin R := ⟨k+1,hk'⟩
  refine ⟨.seq c (.seq d (cmd i j i)), fun b hb reg => ?_⟩
  obtain ⟨hs,hv,ho⟩ := hc b hb reg
  obtain ⟨hs',hv',ho'⟩ := hd b hb (RatProg.eval c b reg)
  obtain ⟨ht,hw,hm'⟩ := spec i j b hb _ (by rw [ho' i (Nat.lt_succ_self k)]; exact hv) hv'
  refine ⟨⟨hs,hs',ht⟩, hw, fun x hx => ?_⟩
  exact (hm' x (ne_of_lt (Fin.lt_def.mpr hx))).trans
    ((ho' x (by omega)).trans (ho x hx))


theorem Calc.add (hf : Calc P f) (hg : Calc P g) : Calc P (fun b => f b + g b) := by
  apply hf.binary hg (· + ·) RatProg.add
  intro R i j b _ reg hi hj
  simp only [RatProg.Safe, RatProg.eval, Function.update_self, Fraction.add_value, hi, hj]
  exact ⟨trivial,trivial,fun _ h => Function.update_of_ne h _ _⟩

theorem Calc.sub (hf : Calc P f) (hg : Calc P g) : Calc P (fun b => f b - g b) := by
  apply hf.binary hg (· - ·) RatProg.sub
  intro R i j b _ reg hi hj
  simp only [RatProg.Safe, RatProg.eval, Function.update_self, Fraction.sub_value, hi, hj]
  exact ⟨trivial,trivial,fun _ h => Function.update_of_ne h _ _⟩

theorem Calc.mul (hf : Calc P f) (hg : Calc P g) : Calc P (fun b => f b * g b) := by
  apply hf.binary hg (· * ·) RatProg.mul
  intro R i j b _ reg hi hj
  simp only [RatProg.Safe, RatProg.eval, Function.update_self, Fraction.mul_value, hi, hj]
  exact ⟨trivial,trivial,fun _ h => Function.update_of_ne h _ _⟩

theorem Calc.div (hf : Calc P f) (hg : Calc P g) (hne : ∀ b, P b → g b ≠ 0) :
    Calc P (fun b => f b / g b) := by
  apply hf.binary hg (· / ·) RatProg.div
  intro R i j b hb reg hi hj
  have hn : (reg j).num ≠ 0 := by rw [ne_eq,num_eq_zero_iff_value_eq_zero,hj]; exact hne b hb
  simp only [RatProg.Safe, RatProg.eval, Function.update_self, safeDiv_value hn, hi, hj]
  exact ⟨hn,trivial,fun _ h => Function.update_of_ne h _ _⟩

theorem Calc.sum {α : Type} (S : Finset α) (a : α → RHS s → ℚ)
    (ha : ∀ i, Calc P (a i)) : Calc P (fun b => ∑ i ∈ S, a i b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Calc.const (P := P) 0)
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (ha i).add ih

def PolyCalc (P : RHS s → Prop) (p : RHS s → Polynomial ℚ) :=
  ∀ k : ℕ, Calc P (fun b => (p b).coeff k)

variable {p q r : RHS s → Polynomial ℚ}

theorem PolyCalc.restrict (hp : PolyCalc P p) (h : ∀ b, P' b → P b) : PolyCalc P' p :=
  fun k => (hp k).restrict h

theorem PolyCalc.congr (hp : PolyCalc P p) (h : ∀ b, P b → p b = q b) : PolyCalc P q :=
  fun k => (hp k).congr fun b hb => by rw [h b hb]

theorem PolyCalc.zero : PolyCalc P (fun _ => 0) := by
  intro k
  simpa using (Calc.const (P := P) 0)

theorem PolyCalc.add (hp : PolyCalc P p) (hq : PolyCalc P q) :
    PolyCalc P (fun b => p b + q b) := by
  intro k
  simp only [coeff_add]
  exact (hp k).add (hq k)

theorem PolyCalc.sub (hp : PolyCalc P p) (hq : PolyCalc P q) :
    PolyCalc P (fun b => p b - q b) := by
  intro k
  simp only [coeff_sub]
  exact (hp k).sub (hq k)

theorem PolyCalc.mul (hp : PolyCalc P p) (hq : PolyCalc P q) :
    PolyCalc P (fun b => p b * q b) := by
  intro k
  simp only [coeff_mul]
  exact Calc.sum _ (fun i : ℕ × ℕ => fun b => (p b).coeff i.1 * (q b).coeff i.2)
    (fun i => (hp i.1).mul (hq i.2))

theorem PolyCalc.deriv (hp : PolyCalc P p) : PolyCalc P (fun b => (p b).derivative) := by
  intro k
  simp only [coeff_derivative]
  exact (hp (k+1)).mul (Calc.const _)

theorem Calc.monoTerm (hf : Calc P f) (d : ℕ) :
    PolyCalc P (fun b => monomial d (f b)) := by
  intro k
  by_cases h : k = d
  · subst k; simp only [coeff_monomial_same]; exact hf
  · simp only [coeff_monomial_of_ne _ h]; exact Calc.const 0

/-- Strict degree cutoff, including the zero polynomial at every cutoff. -/
def Below (p : Polynomial ℚ) (n : ℕ) := p ≠ 0 → p.natDegree < n

theorem PolyCalc.byDegree (hp : PolyCalc P p) (n : ℕ) (hn : ∀ b, P b → Below (p b) n)
    (hz : ∀ A : RHS s → Prop, (∀ b, A b → P b) → (∀ b, A b → p b = 0) → PolyCalc A r)
    (hs : ∀ (d : ℕ), d < n → ∀ A : RHS s → Prop, (∀ b, A b → P b) →
      (∀ b, A b → p b ≠ 0) → (∀ b, A b → (p b).natDegree = d) → PolyCalc A r) :
    PolyCalc P r := by
  induction n generalizing P with
  | zero =>
    apply hz P (fun _ h => h)
    intro b hb
    by_contra h
    exact Nat.not_lt_zero _ (hn b hb h)
  | succ n ih =>
    have hlow : PolyCalc (fun b => P b ∧ (p b).coeff n = 0) r := by
      refine ih (hp.restrict fun _ h => h.1) ?_ ?_ ?_
      · intro b h hne
        have hd := hn b h.1 hne
        have hh : (p b).natDegree ≠ n := by
          intro he
          exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, he, h.2])
        omega
      · exact fun A ha => hz A fun b h => (ha b h).1
      · exact fun d hd A ha => hs d (by omega) A fun b h => (ha b h).1
    have hhigh : PolyCalc (fun b => P b ∧ (p b).coeff n ≠ 0) r := by
      have hne : ∀ b, P b ∧ (p b).coeff n ≠ 0 → p b ≠ 0 :=
        fun b h he => h.2 (by rw [he,coeff_zero])
      exact hs n (by omega) _ (fun _ h => h.1) hne fun b h =>
        natDegree_eq_of_le_of_coeff_ne_zero (Nat.le_of_lt_succ (hn b h.1 (hne b h))) h.2
    exact fun k => (hp n).branch (hlow k) (hhigh k)


def topTerm (p q : Polynomial ℚ) : Polynomial ℚ :=
  monomial (p.natDegree - q.natDegree) (p.leadingCoeff / q.leadingCoeff)

theorem cancel_top {a d : Polynomial ℚ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hle : d.natDegree ≤ a.natDegree) :
    Below (a - topTerm a d * d) a.natDegree := by
  intro hn
  apply natDegree_lt_natDegree hn
  apply degree_sub_lt_left _ ha
  · rw [topTerm, leadingCoeff_mul, leadingCoeff_monomial,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hd)]
  · have hne := div_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hd)
    rw [topTerm, degree_mul, degree_monomial _ hne, degree_eq_natDegree ha,
      degree_eq_natDegree hd, ← Nat.cast_add, Nat.sub_add_cancel hle]

theorem divide_step (a t : Polynomial ℚ) {d : Polynomial ℚ} (hd : d ≠ 0) :
    t + (a - t*d) / d = a / d := by
  have hm : (a - t*d) % d = a % d :=
    mod_eq_of_dvd_sub ⟨-t, by ring⟩
  have he := EuclideanDomain.div_add_mod (a - t*d) d
  rw [hm] at he
  apply mul_left_cancel₀ hd
  apply add_right_cancel (b := a % d)
  calc
    d * (t + (a - t*d) / d) + a % d =
        t*d + (d * ((a - t*d) / d) + a % d) := by ring
    _ = a := by rw [he]; ring
    _ = _ := (EuclideanDomain.div_add_mod a d).symm

/-- Long division. Every cancellation strictly lowers the dividend degree. -/
theorem PolyCalc.quot (hp : PolyCalc P p) (hq : PolyCalc P q)
    (m n : ℕ) (hm : ∀ b, P b → Below (p b) m) (hn : ∀ b, P b → Below (q b) n) :
    PolyCalc P (fun b => p b / q b) := by
  induction m generalizing P p with
  | zero =>
    apply PolyCalc.zero.congr
    intro b hb
    have h : p b = 0 := by
      by_contra h
      exact Nat.not_lt_zero _ (hm b hb h)
    simp [h]
  | succ m ih =>
    apply hp.byDegree (m+1) hm
    · intro A _ hz
      exact PolyCalc.zero.congr fun b hb => by simp [hz b hb]
    intro i hi A ha hpa hia
    apply (hq.restrict ha).byDegree n (fun b hb => hn b (ha b hb))
    · intro Z _ hz
      exact PolyCalc.zero.congr fun b hb => by simp [hz b hb]
    intro j _ Z hz hqz hjz
    have hsub : ∀ b, Z b → P b := fun b hb => ha b (hz b hb)
    by_cases hle : j ≤ i
    · have ht : PolyCalc Z (fun b => topTerm (p b) (q b)) := by
        have hne : ∀ b, Z b → (q b).coeff j ≠ 0 := by
          intro b hb
          rw [← hjz b hb]
          exact leadingCoeff_ne_zero.mpr (hqz b hb)
        apply (((hp i).restrict hsub).div ((hq j).restrict hsub) hne).monoTerm (i-j) |>.congr
        intro b hb
        simp only [topTerm, leadingCoeff, hia b (hz b hb), hjz b hb]
      have hlow : ∀ b, Z b → Below (p b - topTerm (p b) (q b) * q b) m := by
        intro b hb hne
        have he := hia b (hz b hb)
        have he' := hjz b hb
        have h := cancel_top (hpa b (hz b hb)) (hqz b hb) (by omega) hne
        omega
      have hrec := ih ((hp.restrict hsub).sub (ht.mul (hq.restrict hsub)))
        (hq.restrict hsub) hlow (fun b hb => hn b (hsub b hb))
      exact (ht.add hrec).congr fun b hb => divide_step _ _ (hqz b hb)
    · apply PolyCalc.zero.congr
      intro b hb
      symm
      apply (Polynomial.div_eq_zero_iff (hqz b hb)).mpr
      apply degree_lt_degree
      rw [hia b (hz b hb), hjz b hb]
      omega

theorem PolyCalc.rem (hp : PolyCalc P p) (hq : PolyCalc P q)
    (m n : ℕ) (hm : ∀ b, P b → Below (p b) m) (hn : ∀ b, P b → Below (q b) n) :
    PolyCalc P (fun b => p b % q b) :=
  (hp.sub (hq.mul (hp.quot hq m n hm hn))).congr fun _ _ =>
    (EuclideanDomain.mod_eq_sub_mul_div _ _).symm

/-- Euclid recursion with a fixed depth bound, including zero remainders. -/
theorem PolyCalc.gcd (hp : PolyCalc P p) (hq : PolyCalc P q)
    (m n : ℕ) (hm : ∀ b, P b → Below (p b) m) (hn : ∀ b, P b → Below (q b) n) :
    PolyCalc P (fun b => EuclideanDomain.gcd (p b) (q b)) := by
  induction m generalizing P p q n with
  | zero =>
    apply hq.congr
    intro b hb
    have h : p b = 0 := by
      by_contra h
      exact Nat.not_lt_zero _ (hm b hb h)
    rw [h, EuclideanDomain.gcd_zero_left]
  | succ m ih =>
    apply hp.byDegree (m+1) hm
    · intro A ha hz
      exact (hq.restrict ha).congr fun b hb => by rw [hz b hb, EuclideanDomain.gcd_zero_left]
    intro i hi A ha hpa hia
    have hlow : ∀ b, A b → Below (q b % p b) m := by
      intro b hb hne
      have h := natDegree_lt_natDegree hne (degree_mod_lt (q b) (hpa b hb))
      rw [hia b hb] at h
      omega
    have hrec := ih ((hq.rem hp n (m+1) hn hm).restrict ha) (hp.restrict ha)
      (m+1) hlow (fun b hb => hm b (ha b hb))
    exact hrec.congr fun b _ => (EuclideanDomain.gcd_val _ _).symm

theorem PolyCalc.part (hp : PolyCalc P p) (D : ℕ)
    (hn : ∀ b, P b → p b ≠ 0) (hd : ∀ b, P b → (p b).natDegree ≤ D) :
    PolyCalc P (fun b => SquareFreePart.part (p b)) := by
  have h : ∀ b, P b → Below (p b) (D + 1) := fun b hb _ => Nat.lt_succ_of_le (hd b hb)
  have h' : ∀ b, P b → Below (p b).derivative (D + 1) := by
    intro b hb _
    have := natDegree_derivative_le (p b)
    have := hd b hb
    omega
  apply hp.quot (hp.gcd hp.deriv (D+1) (D+1) h h') (D+1) (D+1) h
  intro b hb _
  exact Nat.lt_succ_of_le ((natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
    (hn b hb)).trans (hd b hb))


theorem PolyCalc.pack (hp : PolyCalc P p) (n : ℕ) :
    ∃ N : ℕ, ∀ R ≥ N, ∃ c : RatProg s R, ∀ b, P b → ∀ reg,
      RatProg.Safe c b reg ∧ ∀ i : Fin R, i.val < n →
        (RatProg.eval c b reg i).value = (p b).coeff i.val := by
  induction n with
  | zero => exact ⟨0, fun R _ => ⟨.skip, fun b _ reg =>
      ⟨trivial, fun i hi => (Nat.not_lt_zero _ hi).elim⟩⟩⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := hp n n
    refine ⟨N+M+n+1, fun R hr => ?_⟩
    have hn : n < R := by omega
    obtain ⟨c,hc⟩ := hN R (by omega)
    obtain ⟨d,hd⟩ := hM R hn (by omega)
    refine ⟨.seq c d, fun b hb reg => ?_⟩
    obtain ⟨hs,hv⟩ := hc b hb reg
    obtain ⟨hs',hv',ho⟩ := hd b hb (RatProg.eval c b reg)
    refine ⟨⟨hs,hs'⟩, fun i hi => ?_⟩
    by_cases h : i.val < n
    · simp only [RatProg.eval, ho i h, hv i h]
    · have he : i = ⟨n,hn⟩ := Fin.ext (by simp; omega)
      subst i
      exact hv'

theorem PolyCalc.of_program {D R : ℕ} (prog : RatProg s R) (out : Fin (D+1) → Fin R)
    (hd : ∀ b, P b → (p b).natDegree ≤ D)
    (hv : ∀ b, P b → ∀ reg, RatProg.Safe prog b reg ∧
      ∀ d, (RatProg.eval prog b reg (out d)).value = (p b).coeff d.val) :
    PolyCalc P p := by
  intro k
  by_cases h : k < D+1
  · exact Calc.of_program prog (out ⟨k,h⟩) fun b hb reg =>
      ⟨(hv b hb reg).1, (hv b hb reg).2 _⟩
  · exact (Calc.const 0).congr fun b hb =>
      (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd b hb) (by omega))).symm

open FitSystem Triangulation Circuits Eliminate
variable {m : ℕ} {A : Model s m} {I : Finset (Fin m)}

theorem fit_program (B : FitSystem.Basis A I) (w : RatWeights m) (j : Fin I.card) :
    ∃ (D R : ℕ) (prog : RatProg s R) (out : Fin (D+1) → Fin R),
      ∀ b : RHS s, let q := part (eliminantAt j.castSucc (B.augList w b))
        q ≠ 0 ∧ Squarefree q ∧ q.natDegree ≤ D ∧
        (∀ {F : Face A b}, F.I = I → ∀ f : Fit F w.toReal, aeval (f.a (listed I j)) q = 0) ∧
        ∀ reg, RatProg.Safe prog b reg ∧
          ∀ d, (RatProg.eval prog b reg (out d)).value = q.coeff d.val := by
  obtain ⟨D,R,c,out,hc⟩ := ElimProg.fitEliminant_program B w j.castSucc
  let a := fun b => eliminantAt j.castSucc (B.augList w b)
  have ha : PolyCalc (fun _ => True) a :=
    PolyCalc.of_program c out (fun b _ => (hc b).2.1) (fun b _ => (hc b).2.2)
  have hq := ha.part D (fun b _ => (hc b).1) (fun b _ => (hc b).2.1)
  obtain ⟨N,hn⟩ := hq.pack (D+1)
  obtain ⟨prog,hprog⟩ := hn (N+D+1) (by omega)
  refine ⟨D,N+D+1,prog,fun i => ⟨i.val, by omega⟩,fun b => ?_⟩
  obtain ⟨hne,hsq,hdeg,hroot⟩ := (part_reduction (a b) (hc b).1).spec (hc b).1
  refine ⟨hne,hsq,hdeg.trans (hc b).2.1,?_,fun reg =>
    ⟨(hprog b trivial reg).1,fun d => (hprog b trivial reg).2 _ d.isLt⟩⟩
  intro F hi f
  exact hroot _ (ElimProg.fitEliminant_root B w j hi f).2

end
end SquareFreePart

open FitSystem Triangulation Circuits Polynomial
variable {s m : ℕ} {A : Model s m} {I : Finset (Fin m)}

/-- Ticket 16. Fixed program for a fitted coordinate. The D+1 signed integer
outputs are in increasing order of exponent, with zeros above the actual degree. -/
theorem fitPolynomial (B : FitSystem.Basis A I) (w : RatWeights m) (j : Fin I.card) :
    ∃ (D H : ℕ) (cmd : Cmd) (out : Fin (D+1) → ℕ) (budget : Budget),
      Function.Injective out ∧ ∀ b : RHS s,
      ∃ (Q : Polynomial ℤ) (T : ℕ) (σ : Cmd.Store),
        Q ≠ 0 ∧ Squarefree (Q.map (algebraMap ℤ ℚ)) ∧ Q.natDegree ≤ D ∧
        (∀ {F : Face A b}, F.I = I → ∀ f : Fit F w.toReal,
          0 < Q.natDegree ∧ aeval (f.a (listed I j)) Q = 0) ∧
        (T : ℝ) ≤ budget.soft (inputLength b) ∧ Cmd.Runs cmd (load b) T σ ∧
        ∀ d : Fin (D+1), σ (out d) = intBits (Q.coeff d.val) ∧
          (intBits (Q.coeff d.val)).length ≤ H * inputLength b := by
  obtain ⟨N,K,p,out,hp⟩ := SquareFreePart.fit_program B w j
  let c := Clearing.compile p out
  have h b := Clearing.compile_spec p out b (hp b).1 (hp b).2.2.1
    (hp b).2.2.2.2 (fun _ => fracZero)
  have hlen (b : RHS s) : 1 ≤ inputLength b := by
    have hl := intBits_len_le_inputLength b A.total
    rw [length_intBits] at hl
    omega
  obtain ⟨H,hH⟩ := RatProg.output_bits_linear c
  obtain ⟨budget,hb⟩ := RatProg.fullCmd_soft (P := fun _ => True) c
    (fun b _ => hlen b) (fun b _ => (h b).1)
  refine ⟨N,H,RatProg.fullCmd c,fun d => RatProg.numReg s (Clearing.dst K d),
    budget,?_,fun b => ?_⟩
  · intro i k he
    simp only [RatProg.numReg, Clearing.dst] at he
    exact Fin.ext (by omega)
  obtain ⟨T,ht,hc⟩ := hb b trivial
  obtain ⟨Q,hq,hd,⟨a,ha,he⟩,hr,hval⟩ := (h b).2
  refine ⟨Q,T,_,hq,?_,hd.le.trans (hp b).2.2.1,?_,ht,hc,fun d => ⟨?_,?_⟩⟩
  · rw [he, mul_comm]
    exact (associated_mul_unit_left _ (C a)
      ((isUnit_iff_ne_zero.mpr ha.ne').map C)).squarefree_iff.mpr (hp b).2.1
  · intro F hi f
    have hz := hr _ ((hp b).2.2.2.1 hi f)
    exact ⟨natDegree_pos_of_eval₂_root hq (algebraMap ℤ ℝ) hz (fun x hx => by simpa using hx),hz⟩
  · rw [RatProg.storeOf_numReg]
    exact congrArg intBits (hval d)
  · rw [← hval d]
    exact le_trans (Nat.le_add_right _ _) (hH b (hlen b) (Clearing.dst K d))

end EntropyFiber.ElimCost
