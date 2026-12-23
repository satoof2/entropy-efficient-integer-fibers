module

public import EntropyFiber.Multiply.Emit

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def chooseR (z o : Cmd) := branch 1 skip (pop 1 ;; z) (pop 1 ;; o)

theorem chooseR_step {z o : Cmd} {x y : Word} {p : Deck} {t : ℕ} (b : Bool)
    (h : Step (if b then o else z) (x,y) p t) :
    Step (chooseR z o) (x,b::y) p (t+2) := by
  intro f
  have a := (Step.rightPop x y b).seq h f
  apply Runs.branch (T := t+1)
  cases b <;> exact a.mono (by omega)

/-- Inspect a wrapped word, consuming one digit, keeping its terminator. -/
def peek (f : Option Bool → Cmd) :=
  branch 0 skip (f none) (pop 0 ;; choose (f (some false)) (f (some true)))

def peekR (f : Option Bool → Cmd) :=
  branch 1 skip (f none) (pop 1 ;; chooseR (f (some false)) (f (some true)))

theorem peek_step {f : Option Bool → Cmd} {x y : Word} {p : Deck} {t : ℕ}
    (xs : Word) (h : Step (f xs.head?) (wrap xs.tail ++ x,y) p t) :
    Step (peek f) (wrap xs ++ x,y) p (t+4) := by
  cases xs with
  | nil =>
    intro a
    apply Runs.branch (T := t+3)
    exact (h a).mono (by omega)
  | cons b bs =>
    have g : Step (choose (f (some false)) (f (some true)))
        (b :: (wrap bs ++ x),y) p (t+2) := by
      refine choose_step (x := (wrap bs ++ x,y)) b ?_
      cases b <;> exact h
    intro a
    apply Runs.branch (T := t+3)
    exact (((Step.pop (b :: (wrap bs ++ x),y) true).seq g) a).mono (by omega)

theorem peekR_step {f : Option Bool → Cmd} {x y : Word} {p : Deck} {t : ℕ}
    (ys : Word) (h : Step (f ys.head?) (x,wrap ys.tail ++ y) p t) :
    Step (peekR f) (x,wrap ys ++ y) p (t+4) := by
  cases ys with
  | nil =>
    intro a
    apply Runs.branch (T := t+3)
    exact (h a).mono (by omega)
  | cons b bs =>
    have g : Step (chooseR (f (some false)) (f (some true)))
        (x,b :: (wrap bs ++ y)) p (t+2) := by
      refine chooseR_step b ?_
      cases b <;> exact h
    intro a
    apply Runs.branch (T := t+3)
    exact (((Step.rightPop x (b :: (wrap bs ++ y)) true).seq g) a).mono (by omega)

theorem read_pair (a b : Bool) : Read (readBitCmd ;; readBitCmd) [a,b] 6 :=
  (read_bit a).seq (read_bit b)

namespace Ripple

def sumBit (a b c : Bool) := xor (xor a b) c

/-- For subtraction, complement the first bit in the carry majority gate. -/
def next (sub a b c : Bool) : Bool :=
  ((xor sub a) && b) || (c && (xor sub a || b))

def digit (a : Bool) : ℕ := if a then 1 else 0

theorem add_cell (a b c : Bool) :
    digit (sumBit a b c) + 2 * digit (next false a b c) =
      digit a + digit b + digit c := by cases a <;> cases b <;> cases c <;> decide

theorem sub_cell (a b c : Bool) :
    digit (sumBit a b c) + digit b + digit c =
      digit a + 2 * digit (next true a b c) := by cases a <;> cases b <;> cases c <;> decide

def ripple (sub : Bool) : ℕ → Word → Word → Bool → Word × Bool
  | 0, _, _, c => ([],c)
  | n+1, xs, ys, c =>
    let a := xs.headD false
    let b := ys.headD false
    let out := ripple sub n xs.tail ys.tail (next sub a b c)
    (sumBit a b c :: out.1, out.2)

theorem calc_length (s : Bool) (n : ℕ) (x y : Word) (c : Bool) :
    (ripple s n x y c).1.length = n := by
  induction n generalizing x y c <;> simp [ripple, *]

theorem value_head (x : Word) :
    value x = digit (x.headD false) + 2 * value x.tail := by
  cases x <;> rfl

theorem calc_add (n : ℕ) (x y : Word) (c : Bool) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    value (ripple false n x y c).1 + 2^n * digit (ripple false n x y c).2 =
      value x + value y + digit c := by
  induction n generalizing x y c with
  | zero =>
    simp at hx hy
    subst x y; simp [ripple, value]
  | succ n ih =>
    have h := ih x.tail y.tail (next false (x.headD false) (y.headD false) c)
      (by simp; omega) (by simp; omega)
    have g := add_cell (x.headD false) (y.headD false) c
    rw [value_head x, value_head y]
    simp only [ripple, value, pow_succ]
    unfold digit at *
    linarith

theorem calc_sub (n : ℕ) (x y : Word) (c : Bool) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    value (ripple true n x y c).1 + value y + digit c =
      value x + 2^n * digit (ripple true n x y c).2 := by
  induction n generalizing x y c with
  | zero =>
    simp at hx hy
    subst x y; simp [ripple, value]
  | succ n ih =>
    have h := ih x.tail y.tail (next true (x.headD false) (y.headD false) c)
      (by simp; omega) (by simp; omega)
    have g := sub_cell (x.headD false) (y.headD false) c
    rw [value_head x, value_head y]
    simp only [ripple, value, pow_succ]
    unfold digit at *
    linarith

def writeCell (s c : Bool) (a b : Option Bool) : Cmd :=
  if a.isNone && b.isNone then
    pop 1 ;; push 1 c ;; push 0 false
  else
    push 0 (next s (a.getD false) (b.getD false) c) ;;
    push 0 (sumBit (a.getD false) (b.getD false) c) ;; push 0 true ;; push 0 true

def readCell (s c : Bool) : Cmd := peek fun a => peekR fun b => writeCell s c a b

def body (s : Bool) := choose (readCell s false) (readCell s true)
def program (s : Bool) := emit (body s) (readBitCmd ;; readBitCmd)

def inputs (x y : Word) (c : Bool) : Deck := (c :: wrap x, wrap y)

theorem readCell_step {s c : Bool} {x y : Word} {z : Deck}
    (h : Step (writeCell s c x.head? y.head?) (wrap x.tail,wrap y.tail) z 4) :
    Step (body s) (inputs x y c) z 14 := by
  have a : Step (peekR (writeCell s c x.head?)) (wrap x.tail,wrap y) z 8 := by
    simpa only [List.append_nil] using
      (peekR_step (f := writeCell s c x.head?) (x := wrap x.tail) (y := []) (p := z) (t := 4) y
        (by simpa only [List.append_nil] using h))
  have b : Step (readCell s c) (wrap x,wrap y) z 12 := by
    simpa only [List.append_nil,readCell] using
      (peek_step (f := fun k => peekR (writeCell s c k)) (x := []) (y := wrap y) (p := z) (t := 8) x
        (by simpa only [List.append_nil] using a))
  apply choose_step (x := (wrap x,wrap y)) (t := 12) c
  cases c <;> exact b

theorem done_step (s c : Bool) :
    Step (body s) (inputs [] [] c) (tag false ([false],[c])) 14 := by
  apply readCell_step
  exact ((Step.rightPop [false] [] false).seq
    ((Step.rightPush [false] [] c).seq (Step.push _ false))).mono (by decide)

theorem more_step (s c : Bool) (x y : Word) (h : 0 < max x.length y.length) :
    Step (body s) (inputs x y c)
      (tag true ([true, sumBit (x.headD false) (y.headD false) c] ++
        (inputs x.tail y.tail (next s (x.headD false) (y.headD false) c)).1, wrap y.tail)) 14 := by
  apply readCell_step
  have he : (x.head?.isNone && y.head?.isNone) = false := by
    cases x <;> cases y <;> simp_all
  rw [writeCell, he, ite_eq_right (by decide)]
  have heq (a : Word) : a.head?.getD false = a.headD false := by cases a <;> rfl
  rw [heq, heq]
  exact (Step.push (wrap x.tail,wrap y.tail) (next s (x.headD false) (y.headD false) c)).seq
    ((Step.push _ (sumBit (x.headD false) (y.headD false) c)).seq ((Step.push _ true).seq (Step.push _ true)))

def pairs : Word → Word
  | [] => []
  | b::bs => true :: b :: pairs bs

theorem pairs_wrap (xs : Word) : pairs xs ++ [false] = wrap xs := by
  induction xs <;> simp_all [pairs,wrap]

theorem pairs_length (xs : Word) : (pairs xs).length = 2*xs.length := by
  induction xs <;> simp_all [pairs]; omega

theorem trace (s : Bool) (n : ℕ) (x y : Word) (c : Bool) (hn : max x.length y.length = n) :
    Stream (body s) (readBitCmd ;; readBitCmd) (inputs x y c)
      ([false],[(ripple s n x y c).2]) (pairs (ripple s n x y c).1) (23*n+19) := by
  induction n generalizing x y c with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    exact Stream.stop (done_step s c)
  | succ n ih =>
    let c' := next s (x.headD false) (y.headD false) c
    have a := ih x.tail y.tail c' (by simp only [List.length_tail]; omega)
    rw [show 23*(n+1)+19 = 14+6+3+(23*n+19) by omega]
    exact Stream.more (more_step s c x y (by omega))
      (read_pair true (sumBit (x.headD false) (y.headD false) c)) a

theorem program_step (s : Bool) (x y : Word) (c : Bool) :
    let n := max x.length y.length
    Step (program s) (inputs x y c)
      (wrap (ripple s n x y c).1, [(ripple s n x y c).2]) (31*n+21) := by
  have a := (trace s _ x y c rfl).run
  simp only [pairs_wrap, pairs_length, calc_length] at a
  exact a.mono (by omega)

theorem borrow_iff (x y : Word) :
    (ripple true (max x.length y.length) x y false).2 = true ↔ value x < value y := by
  let n := max x.length y.length
  have h := calc_sub n x y false (le_max_left _ _) (le_max_right _ _)
  have he : value (ripple true n x y false).1 < 2^n :=
    Nat.size_le.mp ((word_size _).trans (calc_length _ _ _ _ _).le)
  change (ripple true n x y false).2 = true ↔ _
  cases hb : (ripple true n x y false).2 <;> simp [hb,digit] at h ⊢ <;> omega

end Ripple
end EntropyFiber.Multiply.Stack
