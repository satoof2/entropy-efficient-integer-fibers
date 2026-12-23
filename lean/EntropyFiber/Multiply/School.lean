module

public import EntropyFiber.Multiply.Batch

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def accNext (b : Bool) (z : ℕ) (y : Word) := 2*z + if b then value y else 0

theorem accNext_size (b : Bool) (z : ℕ) (y : Word) :
    (accNext b z y).size ≤ max z.size y.length + 2 := by
  have d := word_size (false :: z.bits)
  rw [shift_correct, value_bits, List.length_cons, Nat.size_eq_bits_len] at d
  have h := word_size y
  have := sum_size (2*z) (value y)
  cases b <;> simp only [accNext, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

def accBody (b : Bool) :=
  if b then dupWord ;; under readWord (sendWord ;; putSize ;; natPlus)
  else under readWord (putSize ;; trimMachine)

theorem lowZero_step (x y : Word) : Step putSize (wrap x,y) (wrap (false::x),y) 2 :=
  (Step.push _ false).seq (Step.push _ true)

theorem accBody_step (b : Bool) (z : ℕ) (y : Word) :
    Step (accBody b) (wrap y ++ number z,[]) (wrap y ++ number (accNext b z y),[])
      (400*max z.size y.length+450) := by
  cases b with
  | false =>
    have h := ((lowZero_step z.bits []).seq (trim_step _)).bury y
    rw [shift_correct,value_bits,List.length_cons,Nat.size_eq_bits_len] at h
    simp only [accNext, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact h.mono (by omega)
  | true =>
    have a := (dupWord_step y).left (number z)
    rw [List.append_assoc] at a
    have b := pass_step y (number z) []
    rw [List.append_nil] at b
    have c := (b.seq ((lowZero_step z.bits (wrap y)).seq (natPlus_step _ _))).bury y
    rw [shift_correct,value_bits,List.length_cons,Nat.size_eq_bits_len] at c
    exact (a.seq c).mono (by omega)

def schoolStop := flip eraseWord ;; flip sendWord ;; push 0 false
def schoolMore (b : Bool) := flip (accBody b) ;; push 0 true
def schoolBody := choose schoolStop (choose (schoolMore false) (schoolMore true))

theorem schoolMore_step (b : Bool) (z : ℕ) (x y : Word) :
    Step schoolBody (wrap (b::x), wrap y ++ number z)
      (tag true (wrap x, wrap y ++ number (accNext b z y))) (400*max z.size y.length+455) := by
  have h := (accBody_step b z y).flip.frame (wrap x,[])
  simp only [join, Prod.swap, List.nil_append, List.append_nil] at h
  have g : Step (choose (schoolMore false) (schoolMore true))
      (b::wrap x, wrap y ++ number z)
      (tag true (wrap x, wrap y ++ number (accNext b z y))) (400*max z.size y.length+450+1+2) := by
    apply choose_step (x := (wrap x, wrap y ++ number z)) b
    cases b <;> exact h.seq (Step.push _ true)
  exact (choose_step (z := schoolStop) (o := choose (schoolMore false) (schoolMore true))
    true g).mono (by omega)

theorem schoolStop_step (z : ℕ) (y : Word) :
    Step schoolBody (wrap [], wrap y ++ number z)
      (tag false (number z,[])) (54*y.length+58*z.size+61) := by
  have a := (eraseWord_step y).left (number z)
  rw [List.nil_append] at a
  have b := (sendWord_step z.bits).flip
  rw [Nat.size_eq_bits_len] at b
  exact (choose_step (z := schoolStop) (o := choose (schoolMore false) (schoolMore true))
    false (a.flip.seq (b.seq (Step.push _ false)))).mono (by omega)

def accValue (x y : Word) (z : ℕ) := 2^x.length*z + value x.reverse*value y

theorem accValue_cons (x y : Word) (z : ℕ) (b : Bool) :
    accValue (b::x) y z = accValue x y (accNext b z y) := by
  cases b <;> simp [accValue, List.reverse_cons, value_append, value, accNext, pow_succ] <;> ring

theorem school_task (x y : Word) (z M : ℕ) (h : max z.size y.length + 2*x.length ≤ M) :
    Task schoolBody (push 0 false) false (wrap x,wrap y ++ number z)
      (number (accValue x y z),[]) (500*(M+1)*(x.length+1)) := by
  induction x generalizing z with
  | nil =>
    rw [show accValue [] y z = z by simp [accValue,value]]
    apply (tail_done (schoolStop_step z y)).mono
    simp only [List.length_nil] at h ⊢
    omega
  | cons b x ih =>
    rw [accValue_cons, List.length_cons, Nat.mul_succ (500*(M+1)) (x.length+1)]
    rw [List.length_cons] at h
    have := accNext_size b z y
    exact (tail_next (schoolMore_step b z x y) (ih _ (by omega))).mono (by omega)

def school := reverseWord ;; flip sendWord ;; flip (under readWord (push 0 false)) ;;
  iterate schoolBody

theorem school_step (x y : Word) (n : ℕ) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    Step school (wrap x,wrap y) (number (value x*value y),[]) (1800*(n+1)*(n+1)) := by
  have a := (reverseWord_step x).right (wrap y)
  have b := passR_step x.reverse (wrap y) []
  have c := ((Step.push ([],[]) false).bury y).flip.frame (wrap x.reverse,[])
  simp only [join,Prod.swap,List.append_nil,List.nil_append,List.length_reverse] at a b c
  have g := (school_task x.reverse y 0 (3*n)
    (by rw [List.length_reverse,Nat.size_zero]; omega)).run
  rw [show accValue x.reverse y 0 = value x * value y by simp [accValue],List.length_reverse] at g
  apply (a.seq (b.seq (c.seq g))).mono
  nlinarith [Nat.mul_le_mul_left n hx]

end EntropyFiber.Multiply.Stack
