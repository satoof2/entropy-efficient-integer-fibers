module

public import EntropyFiber.Multiply.FFT

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

theorem blockDigit_zero (b n i : ℕ) : blockDigit b n 0 i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [blockDigit, ih]

/-- Taking additional blocks is precisely the zero padding of the transform. -/
theorem blockDigit_extend {b x r n : ℕ} (hb : 0 < b) (hr : r ≤ n)
    (hx : x < b^r) (i : ℕ) : blockDigit b n x i = blockDigit b r x i := by
  induction r generalizing x n i with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [hx, blockDigit_zero]
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih (by omega) ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ])) i

def digits (w m n x : ℕ) : Fin n → RingAt m :=
  fun i => ↑(blockDigit (2^w) n x i.val)

theorem digits_cons {w m : ℕ} (hw : w ≤ m) (n : ℕ) (x : Word) :
    vec (digits w m (n+1) (value x)) =
      (value (x.take w)).bits :: vec (digits w m n (value (x.drop w))) := by
  rw [vec_cons]
  have h : value (x.take w) < modulus m := by
    rw [← (split_digit w x).1]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < 2^w))
      ((Nat.pow_le_pow_right (by decide) hw).trans (Nat.le_succ _))
  simp only [digits, Fin.val_zero, Fin.val_succ, blockDigit, (split_digit w x).1,
    (split_digit w x).2, coeff, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  rfl

def digitStop := eraseWord ;; flip eraseWord ;; push 0 false ;; push 0 false
def digitMore := pop 0 ;; flip dupWord ;; under readWord cut ;; exchange ;;
  trimMachine ;; push 0 true ;; push 0 true
def digitBody := choose digitStop digitMore
def readDigits := emit digitBody recordRead

theorem digitMore_step (n w : ℕ) (x : Word) :
    Step digitBody (unary (n+1) ++ wrap x,unary w)
      (tag true ((true :: number (value (x.take w))) ++ (unary n ++ wrap (x.drop w)),
        unary w)) (180*n+270*w+250) := by
  have a := (dupWord_step (ticks w)).flip.frame (unary n ++ wrap x,[])
  have b := ((cut_step w x).bury (ticks n)).right (unary w)
  have c := (exchange_step (ticks n) (padded w x)).extend (wrap (x.drop w)) (unary w)
  have d := (trim_step (padded w x)).extend (unary n ++ wrap (x.drop w)) (unary w)
  simp only [join, Prod.swap, List.nil_append, List.append_nil, List.append_assoc,
    ticks_length, padded_length, padded_value] at a b c d
  have h := (Step.pop _ false).seq (a.seq (b.seq (c.seq
    (d.seq ((Step.push _ true).seq (Step.push _ true))))))
  rw [unary_succ]
  exact (choose_step (z := digitStop) (o := digitMore) true h).mono (by omega)

theorem digit_trace {w m : ℕ} (hw : w ≤ m) (n : ℕ) (hn : n ≤ 2*m) (x : Word)
    (hx : x.length ≤ w*n) :
    Emits digitBody recordRead (unary n ++ wrap x,unary w)
      ([false],[]) (recordBits (vec (digits w m n (value x))))
      (700*(m+1)*n+100*(m+1)) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.le_zero, List.length_eq_zero_iff] at hx
    subst x
    have a := (eraseWord_step []).right (unary w)
    have b := (eraseWord_step (ticks w)).flip
    simp only [Prod.swap, List.nil_append, List.length_nil, ticks_length] at a b
    have h := choose_step (z := digitStop) (o := digitMore) false (a.seq (b.seq
      ((Step.push _ false).seq (Step.push _ false))))
    apply (Emits.stop (r := recordRead) h).mono
    omega
  | succ n ih =>
    rw [Nat.mul_succ] at hx
    have z := ih (by omega) (x.drop w) (by rw [List.length_drop]; omega)
    have h := Emits.more (digitMore_step n w x) (recordRead_step (value (x.take w)).bits) z
    rw [digits_cons hw]
    change Emits _ _ _ _ ((true :: number _) ++ recordBits _) _
    apply h.mono
    rw [Code.length_wrap, Nat.size_eq_bits_len, Nat.mul_succ (700*(m+1)) n]
    have a := word_size (x.take w)
    rw [List.length_take] at a
    omega

theorem readDigits_step {w m : ℕ} (hw : w ≤ m) (n : ℕ) (hn : n ≤ 2*m) (x : Word)
    (hx : x.length ≤ w*n) :
    Step readDigits (unary n ++ wrap x,unary w)
      (rows (vec (digits w m n (value x))),[]) (720*(m+1)*n+110*(m+1)) := by
  have h := (digit_trace hw n hn x hx).run
  rw [recordBits_end] at h
  apply h.mono
  have := recordBits_length (vec (digits w m n (value x)))
  have := vec_mass (digits w m n (value x))
  nlinarith


def spec (w k : ℕ) := unary w ++ unary k

theorem spec_read (w k : ℕ) : Read readTwo (spec w k) (50*(w+k)+50) := by
  simpa only [spec, unary, ticks_length] using readTwo_step (ticks w) (ticks k)

theorem spec_len (w k : ℕ) : (spec w k).length = 2*(w+k)+2 := by
  rw [spec, List.length_append, unary_len, unary_len]; omega

def expand := doubleUnary ;; doubleUnary ;; exchange

theorem expand_step (w k : ℕ) :
    Step expand (spec w k,[]) (spec k (4*w),[]) (950*w+58*k+262) := by
  have a := (doubleUnary_step w).left (unary k)
  have b := (doubleUnary_step (w+w)).left (unary k)
  have c := exchange_step (ticks (4*w)) (ticks k)
  rw [show w+w+(w+w) = 4*w by omega] at b
  simp only [ticks_length] at c
  exact (a.seq (b.seq c)).mono (by omega)

def putOne := push 0 false ;; push 0 false ;; push 0 true

theorem putOne_step (x y : Word) : Step putOne (x,y) (unary 1 ++ x,y) 3 :=
  (Step.push _ false).seq ((Step.push _ false).seq (Step.push _ true))

def spread := fork readWord ;; expand ;;
  under readWord (dupWord ;; under readWord doubleUnary ;; putOne)

theorem spread_step (w k : ℕ) :
    Step spread (spec w k,[]) (header k 1 (4*w) ++ unary (8*w),unary w)
      (2500*w+120*k+510) := by
  have a := (read_word (ticks w)).fork_step.left (unary k)
  have b := (expand_step w k).right (unary w)
  have c := (doubleUnary_step (4*w)).bury (ticks (4*w))
  rw [show 4*w+4*w = 8*w by omega] at c
  have d := (((dupWord_step (ticks (4*w))).seq (c.seq
    (putOne_step _ _))).bury (ticks k)).right (unary w)
  simp only [Code.length_wrap, ticks_length, List.nil_append] at a b d
  unfold header unary
  simp only [List.append_assoc] at d ⊢
  exact (a.seq (b.seq d)).mono (by omega)

def plan (t : ℕ) := spec (2^t) (t+2+1)

theorem ring_width (t : ℕ) : 2^(t+2) = 4*2^t := by rw [pow_add, Nat.mul_comm]; rfl
theorem row_count (t : ℕ) : Width t = 8*2^t := by
  unfold Width
  rw [pow_succ,ring_width]; omega

theorem forward_data (t : ℕ) (x : Word) (hx : x.length ≤ 2^t*2^t) :
    fft 1 (digits (2^t) (2^(t+2)) (Width t) (value x)) = forward t (value x) := by
  have h : value x < (2^(2^t : ℕ))^(2^t : ℕ) := by
    rw [← pow_mul, ← Nat.size_le]
    exact (word_size x).trans hx
  rw [forward_eq, fft, pow_one]
  apply congrArg (radix _ _)
  funext i
  exact congrArg (Nat.cast : ℕ → RingAt (2^(t+2)))
    (blockDigit_extend (by positivity) (by rw [row_count]; omega) h i.val)

def forwardCmd := spread ;; under readThree readDigits ;; fftCmd

theorem forwardCmd_step (t : ℕ) (x : Word) (hx : x.length ≤ 2^t*2^t) :
    Step forwardCmd (plan t ++ wrap x,[]) (rows (vec (forward t (value x))),[])
      (fftTime (t+2+1) (2^(t+2)) + 2000*(2^(t+2)+1)*Width t) := by
  have hm : 2^t ≤ 2^(t+2) := by rw [ring_width]; omega
  have hn : Width t ≤ 2*2^(t+2) := by rw [row_count, ring_width]; omega
  have hw : x.length ≤ 2^t*Width t := hx.trans (Nat.mul_le_mul_left _ (by rw [row_count]; omega))
  have a := (spread_step (2^t) (t+2+1)).left (wrap x)
  rw [← ring_width, ← row_count, List.append_assoc] at a
  have b := (header_read (t+2+1) 1 (2^(t+2))).under_step (readDigits_step hm (Width t) hn x hw)
  have c := fftCmd_step (k := t+2+1) 1 (digits (2^t) (2^(t+2)) (Width t) (value x))
    (by rw [one_mul]; exact hn)
  rw [forward_data t x hx] at c
  apply (a.seq (b.seq c)).mono
  rw [header_len]
  have ht : t < 2^t := Nat.lt_two_pow_self
  rw [row_count, ring_width]
  nlinarith

end EntropyFiber.Multiply.Stack
