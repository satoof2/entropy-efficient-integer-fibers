module

public import EntropyFiber.Multiply.Digits

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

/-- Flatten in a single pass and a single reversal, even for long lists. -/
def flattenBody := choose (push 0 false) (reverseOnto ;; push 0 true)
def flattenRows := push 1 false ;; iterate flattenBody ;; flip reverseWord

theorem flatten_task (l : List Word) (a : Word) :
    Task flattenBody (push 0 false) false (rows l,wrap a)
      ([],wrap (l.flatten.reverse ++ a)) (16*mass l) := by
  induction l generalizing a with
  | nil =>
    have h := choose_step (z := push 0 false) (o := reverseOnto ;; push 0 true)
      false (Step.push ([],wrap a) false)
    exact (tail_done h).mono (by rw [mass_nil]; omega)
  | cons x xs ih =>
    have f := (reverse_step x a).left (rows xs)
    rw [List.nil_append] at f
    have h := choose_step (z := push 0 false) (o := reverseOnto ;; push 0 true)
      true (f.seq (Step.push _ true))
    rw [List.flatten_cons, List.reverse_append, List.append_assoc]
    apply (tail_next h (ih _)).mono
    rw [mass_cons]; omega

theorem flatten_length (l : List Word) : l.flatten.length ≤ mass l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatten_cons, List.length_append, mass_cons]
    omega

theorem flattenRows_step (l : List Word) :
    Step flattenRows (rows l,[]) (wrap l.flatten,[]) (38*mass l+16) := by
  have a := (flatten_task l []).run
  have b := (reverseWord_step l.flatten.reverse).flip
  rw [List.append_nil] at a
  rw [List.reverse_reverse,List.length_reverse] at b
  exact ((Step.rightPush _ [] false).seq (a.seq b)).mono (by have := flatten_length l; omega)

/-- Multiply by the inverse transform scale using a subtraction butterfly with zero. -/
def scale := under readWord (flip sendWord ;; under readWord sendWord) ;;
  flip (under readWord (push 0 false)) ;; cell true ;; sendWord

def scaled {m : ℕ} (j : ℕ) (x : RingAt m) := -(2^j : RingAt m)*x

theorem scale_step {m : ℕ} (j : ℕ) (hj : j ≤ m) (x : RingAt m) :
    Step scale (unary j ++ unary m,field x) ([],field (scaled j x)) (4800*m+9000) := by
  have a := passR_step (coeff x) [] (unary m)
  rw [List.append_nil] at a
  have b := (sendWord_step (ticks m)).bury (coeff x)
  rw [List.append_nil] at b
  have f := (a.seq b).bury (ticks j)
  have c := ((Step.push ([],[]) false).bury (ticks m)).flip.frame (unary j ++ field x,[])
  simp only [join, Prod.swap, List.append_nil, List.nil_append] at c
  have d := cell_step true j hj (0 : RingAt m) x
  rw [show combine true j (0 : RingAt m) x = scaled j x by simp [combine, scaled]] at d
  have g := sendWord_step (coeff (scaled j x))
  simp only [ticks_length] at f c
  apply (f.seq (c.seq (d.seq g))).mono
  have := coeff_len x
  have := coeff_len (scaled j x)
  omega

def carrySplit := sendWord ;; cut ;; under readWord trimMachine

theorem carrySplit_step (w z : ℕ) :
    Step carrySplit (unary w ++ number z,[]) (wrap (padded w z.bits) ++ number (z/2^w),[])
      (143*w+64*z.size+113) := by
  have a := pass_step (ticks w) (number z) []
  rw [List.append_nil, ticks_length] at a
  have b := (trim_step (z.bits.drop w)).bury (padded w z.bits)
  rw [← (split_digit w z.bits).2, value_bits, List.length_drop,
    Nat.size_eq_bits_len, padded_length] at b
  exact (a.seq ((cut_step w _).seq b)).mono (by omega)

def carryCell := under readWord (scale ;; natPlus) ;; carrySplit

theorem carry_size {m c : ℕ} (hc : c ≤ 2^m) : c.size ≤ m+1 := by
  have h := Nat.size_le_size hc
  rwa [Nat.size_pow] at h

theorem carryCell_step {m : ℕ} (w j : ℕ) (hw : w ≤ m) (hj : j ≤ m)
    (x : RingAt m) (c : ℕ) (hc : c ≤ 2^m) :
    let z := c + (scaled j x).val
    Step carryCell (header w j m ++ number c, field x)
      (wrap (padded w z.bits) ++ number (z/2^w),[]) (5300*m+9800) := by
  let a := (scaled j x).val
  have f := (scale_step j hj x).left (number c)
  rw [List.nil_append] at f
  have g := (f.seq (number_add c a)).bury (ticks w)
  rw [ticks_length, List.append_assoc] at g
  simp only [header,List.append_assoc]
  apply (g.seq (carrySplit_step w (c+a))).mono
  have := carry_size hc
  have := carry_size (show a ≤ 2^m from Nat.le_of_lt_succ (scaled j x).val_lt)
  have := sum_size c a
  omega

def carryMore := (duplicate readThree ;; under readThree carryCell ;;
  swapTop readThree readWord) ;; push 0 true ;; push 0 true
def carryStop := clearHeader ;; under readWord (push 0 false) ;; push 0 true ;; push 0 false
def carryBody := chooseR carryStop carryMore

theorem carryMore_step {m : ℕ} (w j : ℕ) (hw : w ≤ m) (hj : j ≤ m)
    (x : RingAt m) (c : ℕ) (hc : c ≤ 2^m) (y : Word) :
    let z := c + (scaled j x).val
    Step carryBody (header w j m ++ number c,true :: (field x ++ y))
      (tag true ((true :: wrap (padded w z.bits)) ++ (header w j m ++ number (z/2^w)), y))
      (6400*m+10600) := by
  let z := c + (scaled j x).val
  have a := (header_read w j m).duplicate_step.extend (number c) (field x)
  have b := (header_read w j m).under_step (carryCell_step w j hw hj x c hc)
  have d := (swap_step (header_read w j m) (read_word (padded w z.bits))).left (number (z/2^w))
  simp only [List.append_assoc, List.nil_append, header_len, Code.length_wrap, padded_length] at a b d
  have h := (a.seq (b.seq d)).right y
  rw [List.nil_append] at h
  exact (chooseR_step (z := carryStop) (o := carryMore)
    true (h.seq ((Step.push _ true).seq (Step.push _ true)))).mono (by omega)

theorem carryStop_step {m : ℕ} (w j : ℕ) (hw : w ≤ m) (hj : j ≤ m)
    (c : ℕ) (hc : c ≤ 2^m) :
    Step carryBody (header w j m ++ number c,[false])
      (tag false (rows [c.bits],[])) (230*m+200) := by
  have a := (clearHeader_step w j m).left (number c)
  have b := (Step.push ([],[]) false).bury c.bits
  rw [List.nil_append] at a
  rw [List.append_nil,Nat.size_eq_bits_len] at b
  have h := a.seq (b.seq ((Step.push _ true).seq (Step.push _ false)))
  exact (chooseR_step (z := carryStop) (o := carryMore) false h).mono
    (by have := carry_size hc; omega)


def weight {m n : ℕ} (w j : ℕ) (a : Fin n → RingAt m) :=
  ∑ i : Fin n, (scaled j (a i)).val * (2^w)^i.val

theorem weight_cons {m n : ℕ} (w j : ℕ) (a : Fin (n+1) → RingAt m) :
    weight w j a = (scaled j (a 0)).val +
      2^w * weight w j (fun i : Fin n => a i.succ) := by
  unfold weight
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem carry_next {m w c : ℕ} (hw : 0 < w) (hc : c ≤ 2^m) (x : RingAt m) :
    (c+x.val)/2^w ≤ 2^m := by
  have ha : x.val ≤ 2^m := Nat.le_of_lt_succ x.val_lt
  have hb : 2 ≤ 2^w := Nat.le_self_pow (by omega) _
  have h := Nat.mul_le_mul_left (2^m) hb
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.succ_mul]
  omega

theorem carry_trace {m n : ℕ} (w j : ℕ) (hp : 0 < w) (hw : w ≤ m) (hj : j ≤ m)
    (a : Fin n → RingAt m) (c : ℕ) (hc : c ≤ 2^m) :
    ∃ l u v, Emits carryBody recordRead (header w j m ++ number c,rows (vec a))
        (v,[]) u (11000*(m+1)*n+240*(m+1)) ∧
      u ++ v = rows l ∧ value l.flatten = c + weight w j a ∧ mass l ≤ (2*m+5)*(n+1) := by
  induction n generalizing c with
  | zero =>
    refine ⟨[c.bits], [], rows [c.bits], ?_, rfl, ?_, ?_⟩
    · apply (Emits.stop (r := recordRead) (carryStop_step w j hw hj c hc)).mono
      omega
    · simp [weight]
    · rw [mass_cons,mass_nil,Nat.size_eq_bits_len]
      have := carry_size hc
      omega
  | succ n ih =>
    let a' := fun i : Fin n => a i.succ
    let z := c + (scaled j (a 0)).val
    let low := padded w z.bits
    obtain ⟨l,u,v,h,he,hv,hl⟩ := ih a' (z/2^w) (carry_next hp hc (scaled j (a 0)))
    have g := carryMore_step w j hw hj (a 0) c hc (rows (vec a'))
    have hlow : low.length = w := padded_length _ _
    refine ⟨low :: l, (true :: wrap low) ++ u, v, ?_, ?_, ?_, ?_⟩
    · rw [vec_cons,rows_cons]
      apply (Emits.more g (recordRead_step low) h).mono
      rw [Code.length_wrap, hlow, Nat.mul_succ (11000*(m+1))]
      omega
    · rw [List.append_assoc, he, rows_cons]; rfl
    · rw [List.flatten_cons, value_append, hv, hlow, weight_cons]
      have hvlow : value low = z % 2^w := by
        unfold low
        rw [padded_value, ← (split_digit w z.bits).1, value_bits]
      rw [hvlow,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div]
      exact Nat.add_assoc _ _ _
    · rw [mass_cons,hlow,Nat.mul_succ (2*m+5) (n+1)]
      omega

def carryCmd := emit carryBody recordRead ;; flattenRows ;; trimMachine

theorem carryCmd_step {m n : ℕ} (w j : ℕ) (hp : 0 < w) (hw : w ≤ m) (hj : j ≤ m)
    (a : Fin n → RingAt m) :
    Step carryCmd (header w j m ++ number 0,rows (vec a))
      (number (weight w j a),[]) (12000*(m+1)*(n+1)) := by
  obtain ⟨l,u,v,h,he,hv,hl⟩ := carry_trace w j hp hw hj a 0 (Nat.zero_le _)
  have f := h.run
  rw [he] at f
  have g := trim_step l.flatten
  rw [hv,zero_add] at g
  apply (f.seq ((flattenRows_step l).seq g)).mono
  have hu : u.length ≤ mass l := by
    rw [mass,← he,List.length_append]; omega
  have := flatten_length l
  nlinarith

end EntropyFiber.Multiply.Stack
