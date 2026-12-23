module

public import EntropyFiber.Multiply.Chunk
public import EntropyFiber.Multiply.Interface

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

/-- As for arithmetic, the operands are in registers 1 and 2. The second is
a unary displacement so that extending the output is charged to its length. -/
def shiftInput (p : ℤ × ℕ) := bank ([],intBits p.1) (ticks p.2)
def shiftWidth (p : ℤ × ℕ) := (intBits p.1).length + p.2
def loadShift := move 1 0 3 ;; move 2 1 3 ;; wrapSigned ;; flip wrapInput
def shiftCmd (down : Bool) := loadShift ;; signedShift down ;; unwrapSigned

theorem loadShift_runs (x : ℤ) (n : ℕ) :
    Runs loadShift (shiftInput (x,n)) (17*shiftWidth (x,n)+13) (bank (signed x,unary n)) := by
  have a := move_runs (a := 1) (b := 0) (t := 3) (by decide) (by decide) (by decide)
    (bank ([],intBits x) (ticks n)) rfl
  have b := move_runs (a := 2) (b := 1) (t := 3) (by decide) (by decide) (by decide)
    (bank (intBits x,[]) (ticks n)) rfl
  have d := relabel (Equiv.swap 0 1) (wrapInput_runs (ticks n) (signed x))
  rw [bank_swap, bank_swap, ticks_length] at d
  simp at a b
  apply (a.seq (b.seq ((wrapSigned_runs x (ticks n)).seq d))).mono
  simp only [shiftWidth]
  omega

theorem shifted_length (down : Bool) (x : ℤ) (n : ℕ) :
    (intBits (shiftedInt down x n)).length ≤ shiftWidth (x,n) := by
  have h : (shiftedInt down x n).natAbs.size ≤ x.natAbs.size+n := by
    cases down with
    | false =>
      simp only [shiftedInt,Bool.false_eq_true,↓reduceIte,Int.natAbs_mul,Int.natAbs_pow,
        show (2 : ℤ).natAbs = 2 by decide,Nat.size_le,pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    | true =>
      have e (b : Bool) (a : ℕ) : (asInt b a).natAbs = a := by cases b <;> simp [asInt]
      simp only [shiftedInt,↓reduceIte,e]
      exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (Nat.le_add_right _ _)
  simp only [shiftWidth,length_intBits]
  omega

theorem shiftCmd_runs (down : Bool) (x : ℤ) (n : ℕ) :
    Runs (shiftCmd down) (shiftInput (x,n)) (210*(shiftWidth (x,n)+1))
      (bank (intBits (shiftedInt down x n),[])) := by
  apply ((loadShift_runs x n).seq
    ((signedShift_step down x n).closed.seq (unwrapSigned_runs _))).mono
  have h := shifted_length down x n
  simp only [shiftWidth, intBits, List.length_cons] at h ⊢
  omega

theorem shiftCmd_affordable (down : Bool) :
    Affordable (shiftCmd down) shiftWidth (fun _ => 1) shiftInput
      (fun p => bank (intBits (shiftedInt down p.1 p.2),[])) :=
  linear_affordable 210 (by decide) fun p => shiftCmd_runs down p.1 p.2

end EntropyFiber.Multiply.Stack
