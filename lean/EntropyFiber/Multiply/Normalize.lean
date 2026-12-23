module

public import EntropyFiber.Multiply.Ripple

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def bitOut (b : Bool) := push 1 b ;; push 1 true ;; push 0 true
def reverseBody := choose (push 0 false) (choose (bitOut false) (bitOut true))
def reverseOnto := iterate reverseBody

theorem reverse_task (x y : Word) :
    Task reverseBody (push 0 false) false (wrap x,wrap y)
      ([],wrap (x.reverse ++ y)) (22*x.length+10) := by
  induction x generalizing y with
  | nil =>
    have h : Step reverseBody (wrap [], wrap y) (tag false ([],wrap y)) 3 :=
      choose_step (x := ([],wrap y)) false (Step.push _ false)
    exact tail_done h
  | cons b x ih =>
    have bit : Step (if b then bitOut true else bitOut false)
        (wrap x,wrap y) (tag true (wrap x,wrap (b::y))) 3 := by
      cases b <;> exact (Step.rightPush _ _ _).seq
        ((Step.rightPush _ _ true).seq (Step.push _ true))
    have body : Step reverseBody (wrap (b::x),wrap y)
        (tag true (wrap x,wrap (b::y))) 7 :=
      choose_step (x := (b :: wrap x,wrap y)) true
        (choose_step (x := (wrap x,wrap y)) b bit)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply (tail_next body (ih (b::y))).mono
    simp only [List.length_cons]; omega

theorem reverse_step (x y : Word) :
    Step reverseOnto (wrap x,wrap y) ([],wrap (x.reverse ++ y)) (22*x.length+12) :=
  (reverse_task x y).run

def reverseWord := push 1 false ;; reverseOnto

theorem reverseWord_step (x : Word) :
    Step reverseWord (wrap x,[]) ([],wrap x.reverse) (22*x.length+13) := by
  have h := (Step.rightPush (wrap x) [] false).seq (reverse_step x [])
  rw [List.append_nil] at h
  exact h.mono (by omega)

def strip : Word → Word
  | [] => []
  | false::xs => strip xs
  | true::xs => true::xs

def stripBody := choose (push 0 false ;; push 0 false)
  (choose (push 0 true) (push 0 true ;; push 0 true ;; push 0 false))

def stripMachine := iterate stripBody

theorem strip_task (x : Word) :
    Task stripBody (push 0 false) false (wrap x,[]) (wrap (strip x),[]) (20*x.length+14) := by
  induction x with
  | nil =>
    have h : Step stripBody (wrap [],[]) (tag false (wrap [],[])) 4 :=
      choose_step (x := ([],[])) false ((Step.push _ false).seq (Step.push _ false))
    exact (tail_done h).mono (by decide)
  | cons b xs ih =>
    cases b with
    | false =>
      have h : Step stripBody (wrap (false::xs),[]) (tag true (wrap xs,[])) 5 :=
        choose_step (x := (false :: wrap xs,[])) true
          (choose_step (x := (wrap xs,[])) false (Step.push _ true))
      apply (tail_next h ih).mono
      simp only [List.length_cons]; omega
    | true =>
      have h : Step stripBody (wrap (true::xs),[]) (tag false (wrap (true::xs),[])) 7 :=
        choose_step (x := (true :: wrap xs,[])) true
          (choose_step (x := (wrap xs,[])) true
            ((Step.push _ true).seq ((Step.push _ true).seq (Step.push _ false))))
      apply (tail_done h).mono
      omega

theorem strip_length (x : Word) : (strip x).length ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons b xs ih => cases b <;> simp [strip]; omega

def trim (x : Word) := (strip x.reverse).reverse

theorem trim_cons (b : Bool) (xs : Word) :
    trim (b :: xs) = if trim xs = [] ∧ b = false then [] else b :: trim xs := by
  unfold trim
  rw [List.reverse_cons]
  generalize xs.reverse = ys
  induction ys with
  | nil => cases b <;> rfl
  | cons a ys ih =>
    cases a with
    | false => exact ih
    | true => simp [strip, List.reverse_append]

theorem trim_bits (x : Word) : trim x = (value x).bits := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [trim_cons, ih, value]
    cases b with
    | true => simp; rw [Nat.add_comm 1, Nat.bit1_bits]
    | false =>
      by_cases h : value xs = 0
      · simp [h]
      · have hn : (value xs).bits ≠ [] := by
          intro he
          have := EntropyFiber.value_bits (value xs)
          rw [he] at this
          exact h this.symm
        simp [hn, Nat.bit0_bits _ h]

def trimMachine := reverseWord ;; flip stripMachine ;; flip reverseWord

theorem trim_step (x : Word) :
    Step trimMachine (wrap x,[]) (wrap (value x).bits,[]) (64*x.length+42) := by
  rw [← trim_bits]
  have h := (reverseWord_step x).seq
    ((strip_task x.reverse).run.flip.seq (reverseWord_step (strip x.reverse)).flip)
  apply h.mono
  have hl := strip_length x.reverse
  simp only [List.length_reverse] at hl ⊢
  omega

/-- Attach a carry as the highest bit, preserving the lower bits and the tails. -/
def appendBit (b : Bool) :=
  reverseWord ;; push 0 false ;; push 0 b ;; push 0 true ;; flip reverseOnto

theorem appendBit_step (b : Bool) (x : Word) :
    Step (appendBit b) (wrap x,[]) (wrap (x ++ [b]),[]) (44*x.length+28) := by
  have h := (reverseWord_step x).seq
    ((Step.push ([],wrap x.reverse) false).seq ((Step.push _ b).seq ((Step.push _ true).seq
      (reverse_step x.reverse [b]).flip)))
  simp only [List.reverse_reverse, List.length_reverse] at h
  exact h.mono (by omega)

def finishCarry := chooseR (appendBit false) (appendBit true)

theorem finishCarry_step (x : Word) (b : Bool) :
    Step finishCarry (wrap x,[b]) (wrap (x ++ [b]),[]) (44*x.length+30) := by
  apply chooseR_step (t := 44*x.length+28) b
  cases b <;> exact appendBit_step _ _

theorem value_append (x y : Word) :
    value (x ++ y) = value x + 2^x.length * value y := by
  induction x with
  | nil => simp [value]
  | cons b x ih => simp [value, ih, pow_succ]; ring

theorem value_single (b : Bool) : value [b] = Ripple.digit b := by cases b <;> rfl

def plus := push 0 false ;; Ripple.program false ;; finishCarry

theorem plus_raw (x y : Word) :
    ∃ z : Word, value z = value x + value y ∧ z.length = max x.length y.length + 1 ∧
      Step plus (wrap x,wrap y) (wrap z,[]) (75*max x.length y.length+52) := by
  let n := max x.length y.length
  let a := Ripple.ripple false n x y false
  have hl : a.1.length = n := Ripple.calc_length _ _ _ _ _
  have g := Ripple.calc_add n x y false (le_max_left _ _) (le_max_right _ _)
  change value a.1 + 2^n * Ripple.digit a.2 = _ at g
  refine ⟨a.1 ++ [a.2], ?_, by simp [hl,n], ?_⟩
  · rw [value_append, value_single, hl]
    exact g
  · have b := finishCarry_step a.1 a.2
    rw [hl] at b
    apply ((Step.push (wrap x,wrap y) false).seq ((Ripple.program_step false x y false).seq b)).mono
    unfold n; omega

def natPlus := plus ;; trimMachine

theorem natPlus_step (x y : Word) :
    Step natPlus (wrap x,wrap y) (wrap (value x + value y).bits,[])
      (139*max x.length y.length+158) := by
  obtain ⟨z,hz,hl,g⟩ := plus_raw x y
  have a := trim_step z
  rw [hz, hl] at a
  exact (g.seq a).mono (by omega)

def minus := push 0 false ;; Ripple.program true
def borrow := minus ;; discard readWord

theorem minus_raw (x y : Word) :
    ∃ z : Word, ∃ b : Bool, z.length = max x.length y.length ∧
      value z + value y = value x + 2^z.length * Ripple.digit b ∧
      (b = true ↔ value x < value y) ∧
      Step minus (wrap x,wrap y) (wrap z,[b]) (31*max x.length y.length+22) := by
  let n := max x.length y.length
  let a := Ripple.ripple true n x y false
  have hl : a.1.length = n := Ripple.calc_length _ _ _ _ _
  refine ⟨a.1,a.2,hl,?_,Ripple.borrow_iff _ _,?_⟩
  · rw [hl]
    exact Ripple.calc_sub n x y false (le_max_left _ _) (le_max_right _ _)
  · exact ((Step.push (wrap x,wrap y) false).seq (Ripple.program_step true x y false)).mono
      (by omega)

theorem borrow_step (x y : Word) :
    Step borrow (wrap x,wrap y) ([],[decide (value x < value y)])
      (85*max x.length y.length+50) := by
  obtain ⟨z,b,hl,_,hb,h⟩ := minus_raw x y
  have eq : decide (value x < value y) = b := by cases b <;> simp_all
  rw [eq]
  have d := (read_word z).discard_step.extend [] [b]
  simp only [List.append_nil, List.nil_append, Code.length_wrap, hl] at d
  exact (h.seq d).mono (by omega)

def complementWord := send readWord ;; push 0 false ;; minus ;; pop 1

theorem complementWord_step (x : Word) (hx : 0 < value x) :
    ∃ z : Word, z.length = x.length ∧ value z + value x = 2^x.length ∧
      Step complementWord (wrap x,[]) (wrap z,[]) (89*x.length+54) := by
  obtain ⟨z,b,hl,he,hb,h⟩ := minus_raw [] x
  simp [value,hx] at hb
  subst b
  simp [value, Ripple.digit] at he hl
  have a := (read_word x).send_step
  rw [Code.length_wrap] at a
  refine ⟨z,hl,by simpa [hl] using he,?_⟩
  apply (a.seq ((Step.push ([],wrap x) false).seq (h.seq (Step.rightPop _ [] true)))).mono
  simp only [List.length_nil, Nat.zero_max]
  omega

/-- Standard signed input with the magnitude delimited for use inside a larger frame. -/
def signed (z : ℤ) : Word := decide (z < 0) :: wrap (natBits z.natAbs)

def asInt (s : Bool) (x : ℕ) : ℤ := if s then -(x : ℤ) else (x : ℤ)

theorem asInt_correct (z : ℤ) : asInt (decide (z < 0)) z.natAbs = z := by
  simp only [asInt, decide_eq_true_eq]; split <;> omega

def signOutput (s : Bool) := branch 0 skip
  (push 0 false ;; push 0 true ;; push 0 false) (push 0 s)

theorem signOutput_step (s : Bool) (x : ℕ) :
    Step (signOutput s) (wrap x.bits,[]) (signed (asInt s x),[]) 4 := by
  by_cases h : x = 0
  · subst x
    have e : asInt s 0 = 0 := by simp [asInt]
    rw [e]
    intro f
    apply Runs.branch (T := 3)
    exact ((Step.push ([false],[]) false).seq
      ((Step.push _ true).seq (Step.push _ false))) f
  · have ha : (asInt s x).natAbs = x := by cases s <;> simp [asInt]
    have hs : decide (asInt s x < 0) = s := by
      cases s <;> simp [asInt]; omega
    have hn : x.bits ≠ [] := by
      intro he
      have := EntropyFiber.value_bits x
      rw [he] at this
      exact h this.symm
    unfold signed
    rw [ha, hs, natBits, ite_eq_right h]
    cases he : x.bits with
    | nil => contradiction
    | cons b bs =>
      intro f
      apply Runs.branch (T := 3)
      exact ((Step.push (wrap (b::bs),[]) s) f).mono (by decide)

def absOut (s : Bool) := trimMachine ;; signOutput s

theorem absOut_step (s : Bool) (x : Word) :
    Step (absOut s) (wrap x,[]) (signed (asInt s (value x)),[]) (64*x.length+46) :=
  (trim_step x).seq (signOutput_step s (value x))

def diffOut (s : Bool) :=
  minus ;; chooseR (absOut s) (complementWord ;; absOut (!s))

theorem diffOut_step (s : Bool) (x y : Word) :
    Step (diffOut s) (wrap x,wrap y)
      (signed (asInt s (value x) - asInt s (value y)),[]) (184*max x.length y.length+124) := by
  obtain ⟨z,b,hl,he,hb,h⟩ := minus_raw x y
  have a : Step (if b then complementWord ;; absOut (!s) else absOut s)
      (wrap z,[]) (signed (asInt s (value x) - asInt s (value y)),[]) (153*z.length+100) := by
    cases b with
    | false =>
      simp [Ripple.digit] at he
      have eq : asInt s (value x) - asInt s (value y) = asInt s (value z) := by
        cases s <;> simp [asInt] <;> omega
      rw [eq]
      exact (absOut_step s z).mono (by omega)
    | true =>
      simp [Ripple.digit] at he
      have hy : value y < 2^z.length := by
        rw [hl]
        exact Nat.size_le.mp ((word_size y).trans (le_max_right _ _))
      obtain ⟨u,hu,huv,g⟩ := complementWord_step z (by omega)
      have eq : asInt s (value x) - asInt s (value y) = asInt (!s) (value u) := by
        cases s <;> simp [asInt] <;> omega
      rw [eq]
      exact (g.seq (absOut_step _ u)).mono (by omega)
  exact (h.seq (chooseR_step b a)).mono (by omega)

def sameOut (s : Bool) := natPlus ;; signOutput s

theorem sameOut_step (s : Bool) (x y : Word) :
    Step (sameOut s) (wrap x,wrap y)
      (signed (asInt s (value x) + asInt s (value y)),[]) (139*max x.length y.length+162) := by
  have e : asInt s (value x) + asInt s (value y) = asInt s (value x + value y) := by
    cases s <;> simp [asInt,add_comm]
  rw [e]
  exact (natPlus_step x y).seq (signOutput_step s _)

def signedBranch (sub a b : Bool) : Cmd :=
  if a == xor sub b then sameOut a else diffOut a

def signedArith (sub : Bool) := choose
  (chooseR (signedBranch sub false false) (signedBranch sub false true))
  (chooseR (signedBranch sub true false) (signedBranch sub true true))

theorem signedBranch_step (sub a b : Bool) (x y : Word) :
    Step (signedBranch sub a b) (wrap x,wrap y)
      (signed (asInt a (value x) + if sub then -asInt b (value y) else asInt b (value y)),[])
      (184*max x.length y.length+162) := by
  have add := (sameOut_step a x y).mono
    (show 139*max x.length y.length+162 ≤ 184*max x.length y.length+162 by omega)
  have diff := (diffOut_step a x y).mono
    (show 184*max x.length y.length+124 ≤ 184*max x.length y.length+162 by omega)
  cases sub <;> cases a <;> cases b <;>
    simp [signedBranch,asInt,sub_eq_add_neg] at add diff ⊢ <;> assumption

theorem signedArith_step (sub : Bool) (x y : ℤ) :
    Step (signedArith sub) (signed x,signed y)
      (signed (if sub then x-y else x+y),[])
      (184*max (natBits x.natAbs).length (natBits y.natAbs).length+166) := by
  let a := decide (x < 0)
  let b := decide (y < 0)
  have e := signedBranch_step sub a b (natBits x.natAbs) (natBits y.natAbs)
  dsimp [a,b] at e
  rw [value_eq_machine, value_eq_machine, value_natBits, value_natBits,
    asInt_correct, asInt_correct] at e
  rw [show (if sub then x-y else x+y) = x + (if sub then -y else y) by
    cases sub <;> simp [sub_eq_add_neg]]
  let m := 184*max (natBits x.natAbs).length (natBits y.natAbs).length+162
  have d : Step (chooseR (signedBranch sub a false) (signedBranch sub a true))
      (wrap (natBits x.natAbs),signed y) (signed (x + if sub then -y else y),[]) (m+2) := by
    apply chooseR_step (t := m) b
    change Step (signedBranch sub a b) _ _ m at e
    cases hb : b <;> rw [hb] at e <;> exact e
  apply choose_step (x := (wrap (natBits x.natAbs),signed y)) (t := m+2) a
  cases ha : a <;> rw [ha] at d <;> exact d


def signOnly := choose (discard readWord ;; push 0 false) (discard readWord ;; push 0 true)

theorem signOnly_step (x : ℤ) :
    Step signOnly (signed x,[]) ([decide (x < 0)],[]) (54*(natBits x.natAbs).length+31) := by
  have d := (read_word (natBits x.natAbs)).discard_step
  rw [Code.length_wrap] at d
  let b := decide (x < 0)
  have h := d.seq (Step.push _ b)
  have g : Step (if b then discard readWord ;; push 0 true else discard readWord ;; push 0 false)
      (wrap (natBits x.natAbs),[]) ([b],[]) (54*(natBits x.natAbs).length+29) := by
    cases e : b <;> rw [e] at h <;> exact h.mono (by omega)
  exact choose_step b g

def signedLess := signedArith true ;; signOnly

theorem signedLess_step (x y : ℤ) :
    Step signedLess (signed x,signed y) ([decide (x < y)],[])
      (238*max (natBits x.natAbs).length (natBits y.natAbs).length + 251) := by
  let n := max x.natAbs.size y.natAbs.size
  have hn : (x-y).natAbs.size ≤ n+1 := by
    rw [Nat.size_le, pow_succ]
    have hx := Nat.size_le.mp (le_max_left x.natAbs.size y.natAbs.size)
    have hy := Nat.size_le.mp (le_max_right x.natAbs.size y.natAbs.size)
    unfold n
    omega
  have h := signOnly_step (x-y)
  rw [show decide (x-y < 0) = decide (x < y) by simp [sub_neg]] at h
  apply ((signedArith_step true x y).seq h).mono
  simp only [length_natBits]
  unfold n at hn
  omega

end EntropyFiber.Multiply.Stack
