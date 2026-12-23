module

public import EntropyFiber.Multiply.Interface

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

abbrev number (n : ℕ) := wrap n.bits
def ticks (n : ℕ) : Word := List.replicate n false
def unary (n : ℕ) : Word := wrap (ticks n)

@[simp] theorem value_bits (n : ℕ) : value n.bits = n := by
  rw [value_eq_machine, EntropyFiber.value_bits]

@[simp] theorem ticks_length (n : ℕ) : (ticks n).length = n := List.length_replicate
@[simp] theorem unary_zero : unary 0 = [false] := rfl
theorem unary_succ (n : ℕ) : unary (n+1) = true :: false :: unary n := by
  simp only [unary, ticks, List.replicate_succ, wrap]

theorem ticks_add (a b : ℕ) : ticks (a+b) = ticks a ++ ticks b := by
  simp only [ticks, List.replicate_add]

@[simp] theorem ticks_value (n : ℕ) : value (ticks n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ticks, List.replicate_succ, value] at *; simp [ih]

theorem number_len (n : ℕ) : (number n).length = 2*n.size+1 := by
  rw [number, Code.length_wrap, Nat.size_eq_bits_len]

theorem unary_len (n : ℕ) : (unary n).length = 2*n+1 := by
  rw [unary, Code.length_wrap, ticks_length]

/-- Read exactly the indicated number of digits. The unused suffix remains a word.
If the source runs out, fill the remainder with zeroes. -/
def cutDigit (b : Bool) := push 0 b ;; push 0 true ;; push 0 true
def cutBody := chooseR (push 0 false ;; push 0 false)
  (pop 1 ;; peek (fun b => cutDigit (b.getD false)))
def cut := emit cutBody (readBitCmd ;; readBitCmd)

theorem cut_trace (n : ℕ) (x : Word) :
    Stream cutBody (readBitCmd ;; readBitCmd) (wrap x,unary n)
      (false :: wrap (x.drop n),[]) (Ripple.pairs (padded n x)) (19*n+9) := by
  induction n generalizing x with
  | zero =>
    have a : Step cutBody (wrap x,unary 0) (tag false (false :: wrap (x.drop 0),[])) 4 :=
      chooseR_step (x := wrap x) (y := []) false
        ((Step.push _ false).seq (Step.push _ false))
    exact Stream.stop a
  | succ n ih =>
    have g : Step (peek (fun b => cutDigit (b.getD false))) (wrap x,unary n)
        (tag true ([true,x.headD false] ++ wrap x.tail,unary n)) 7 := by
      have z := peek_step (x := []) (y := unary n) (t := 3)
        (f := fun b => cutDigit (b.getD false))
        (p := tag true ([true,x.headD false] ++ wrap x.tail,unary n)) x
      simp only [List.append_nil] at z
      apply z
      have eq : x.head?.getD false = x.headD false := by cases x <;> rfl
      rw [eq]
      exact (Step.push _ (x.headD false)).seq ((Step.push _ true).seq (Step.push _ true))
    have body : Step cutBody (wrap x,unary (n+1))
        (tag true ([true,x.headD false] ++ wrap x.tail,unary n)) 10 := by
      rw [unary_succ]
      exact chooseR_step true ((Step.rightPop _ _ false).seq g)
    have recRun := ih x.tail
    have he : x.tail.drop n = x.drop (n+1) := by cases x <;> simp
    rw [he] at recRun
    rw [show 19*(n+1)+9 = 10+6+3+(19*n+9) by omega]
    exact Stream.more body (read_pair true (x.headD false)) recRun

theorem cut_step (n : ℕ) (x : Word) :
    Step cut (wrap x,unary n) (wrap (padded n x) ++ wrap (x.drop n),[]) (27*n+11) := by
  have a := (cut_trace n x).run
  simp only [Ripple.pairs_length, padded_length] at a
  rw [← Ripple.pairs_wrap (padded n x), List.append_assoc, List.singleton_append]
  exact a.mono (by omega)

/-- Concatenate lower digits on tape 0 with higher digits on tape 1. -/
def concatWords := reverseWord ;; flip reverseOnto

theorem concat_step (x y : Word) :
    Step concatWords (wrap x ++ wrap y,[]) (wrap (x++y),[]) (44*x.length+25) := by
  have a := (reverseWord_step x).extend (wrap y) []
  simp only [List.append_nil, List.nil_append] at a
  have b := (reverse_step x.reverse y).flip
  rw [List.reverse_reverse, List.length_reverse] at b
  exact (a.seq b).mono (by omega)

theorem shift_value (x : Word) (n : ℕ) : value (ticks n ++ x) = 2^n * value x := by
  rw [value_append, ticks_value, ticks_length, zero_add]

def shiftUp := concatWords ;; trimMachine
def shiftDown := cut ;; discard readWord ;; trimMachine

theorem shiftUp_step (n : ℕ) (x : Word) :
    Step shiftUp (unary n ++ wrap x,[]) (number (2^n * value x),[]) (108*n+64*x.length+67) := by
  have a := concat_step (ticks n) x
  have b := trim_step (ticks n ++ x)
  rw [ticks_length] at a
  rw [shift_value, List.length_append, ticks_length] at b
  exact (a.seq b).mono (by omega)

theorem shiftDown_step (n : ℕ) (x : Word) :
    Step shiftDown (wrap x,unary n) (number (value x / 2^n),[]) (81*n+64*x.length+81) := by
  have d := (read_word (padded n x)).discard_step.extend (wrap (x.drop n)) []
  simp only [List.nil_append, Code.length_wrap, padded_length] at d
  rw [(split_digit n x).2]
  apply ((cut_step n x).seq (d.seq (trim_step _))).mono
  rw [List.length_drop]; omega

/-- Signed shifts preserve the sign except when the result is zero. The right
shift truncates towards zero, including for negative inputs. -/
def signedUp := flip (send readWord) ;; concatWords
def shiftBranch (down s : Bool) :=
  if down then shiftDown ;; signOutput s else signedUp ;; absOut s
def signedShift (down : Bool) := choose (shiftBranch down false) (shiftBranch down true)

def shiftedInt (down : Bool) (z : ℤ) (n : ℕ) : ℤ :=
  if down then asInt (decide (z < 0)) (z.natAbs / 2^n) else z * 2^n

theorem signedShift_step (down : Bool) (z : ℤ) (n : ℕ) :
    Step (signedShift down) (signed z, unary n) (signed (shiftedInt down z n),[])
      (166*n+64*(natBits z.natAbs).length+103) := by
  let b := decide (z < 0)
  let x := natBits z.natAbs
  have hx : value x = z.natAbs := by rw [value_eq_machine]; exact value_natBits _
  have g : Step (shiftBranch down b) (wrap x, unary n) (signed (shiftedInt down z n),[])
      (166*n+64*x.length+101) := by
    cases down with
    | true =>
      have a := shiftDown_step n x
      rw [hx] at a
      exact (a.seq (signOutput_step b _)).mono (by omega)
    | false =>
      have a := (read_word (ticks n)).send_step.flip.extend (wrap x) []
      simp only [List.nil_append, List.append_nil, Code.length_wrap, ticks_length] at a
      have u := concat_step (ticks n) x
      have v := absOut_step b (ticks n ++ x)
      have e : asInt b (2^n * z.natAbs) = z * 2^n := by
        calc
          _ = asInt b z.natAbs * 2^n := by cases b <;> simp [asInt] <;> ring
          _ = _ := by rw [asInt_correct]
      rw [shift_value, hx, e, List.length_append, ticks_length] at v
      rw [ticks_length] at u
      exact ((a.seq u).seq v).mono (by omega)
  apply choose_step (x := (wrap x,unary n)) (t := 166*n+64*x.length+101) b
  cases e : b <;> rw [e] at g <;> exact g

end EntropyFiber.Multiply.Stack
