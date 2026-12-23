module

public import EntropyFiber.Multiply.Chunk

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

namespace Step
variable {p : Cmd} {a b x y : Word} {t : ℕ}

theorem left (h : Step p (a,b) (x,y) t) (u : Word) :
    Step p (a++u,b) (x++u,y) t := by simpa only [List.append_nil] using h.extend u []

theorem right (h : Step p (a,b) (x,y) t) (u : Word) :
    Step p (a,b++u) (x,y++u) t := by simpa only [List.append_nil] using h.extend [] u

theorem bury (h : Step p (a,b) (x,y) t) (u : Word) :
    Step (under readWord p) (wrap u ++ a,b) (wrap u ++ x,y) (t+58*u.length+30) := by
  have g := (read_word u).under_step h
  rw [Code.length_wrap] at g
  exact g.mono (by omega)

theorem buryR (h : Step p (a,b) (x,y) t) (u : Word) :
    Step (Stack.flip (under readWord (Stack.flip p))) (a,wrap u ++ b) (x,wrap u ++ y)
      (t+58*u.length+30) := (h.flip.bury u).flip

end Step

def sendWord := send readWord
def eraseWord := discard readWord
def dupWord := fork readWord ;; flip sendWord

theorem sendWord_step (x : Word) :
    Step sendWord (wrap x,[]) ([],wrap x) (58*x.length+30) := by
  have h := (read_word x).send_step
  rw [Code.length_wrap] at h
  exact h.mono (by omega)

theorem eraseWord_step (x : Word) :
    Step eraseWord (wrap x,[]) ([],[]) (54*x.length+28) := by
  have h := (read_word x).discard_step
  rw [Code.length_wrap] at h
  exact h.mono (by omega)

theorem dupWord_step (x : Word) :
    Step dupWord (wrap x,[]) (wrap x ++ wrap x,[]) (118*x.length+61) := by
  have h := (read_word x).fork_step
  rw [Code.length_wrap] at h
  have g := (sendWord_step x).flip.frame (wrap x,[])
  simp only [join, Prod.fst_swap, Prod.snd_swap, List.nil_append, List.append_nil] at g
  exact (h.seq g).mono (by omega)

theorem pass_step (x y k : Word) :
    Step sendWord (wrap x ++ y,k) (y,wrap x ++ k) (58*x.length+30) := by
  simpa only [List.nil_append] using (sendWord_step x).extend y k

theorem passR_step (x y k : Word) :
    Step (flip sendWord) (k,wrap x ++ y) (wrap x ++ k,y) (58*x.length+30) :=
  (pass_step x y k).flip

def exchange := swapTop readWord readWord

theorem exchange_step (x y : Word) :
    Step exchange (wrap x ++ wrap y,[]) (wrap y ++ wrap x,[]) (116*x.length+58*y.length+90) := by
  have h := swap_step (read_word x) (read_word y)
  rw [Code.length_wrap, Code.length_wrap] at h
  exact h.mono (by omega)

def nonnegSub := minus ;; pop 1 ;; trimMachine

theorem nonnegSub_step (x y : Word) (hle : value y ≤ value x) :
    Step nonnegSub (wrap x,wrap y) (number (value x - value y),[])
      (95*max x.length y.length+65) := by
  obtain ⟨z,b,hl,he,hb,h⟩ := minus_raw x y
  have e : b = false := by cases b <;> simp_all; omega
  subst b
  simp [Ripple.digit] at he
  have a := trim_step z
  rw [hl, show value z = value x - value y by omega] at a
  exact (h.seq ((Step.rightPop _ [] false).seq a)).mono (by omega)

theorem number_add (x y : ℕ) :
    Step natPlus (number x,number y) (number (x+y),[])
      (139*max x.size y.size+158) := by
  simpa only [number, value_bits, Nat.size_eq_bits_len] using natPlus_step x.bits y.bits

theorem number_sub (x y : ℕ) (h : y ≤ x) :
    Step nonnegSub (number x,number y) (number (x-y),[])
      (95*max x.size y.size+65) := by
  simpa only [number, value_bits, Nat.size_eq_bits_len] using
    nonnegSub_step x.bits y.bits (by simpa using h)

/-- One subtraction suffices for values below twice the modulus. -/
def reduceOnce := dupWord ;; minus ;; chooseR (under readWord eraseWord ;; trimMachine) eraseWord

theorem reduceOnce_step (x p : ℕ) (hx : x < 2*p) :
    Step reduceOnce (number x,number p) (number (x%p),[]) (325*max x.size p.size+185) := by
  have a := (dupWord_step x.bits).right (number p)
  simp only [List.nil_append, Nat.size_eq_bits_len] at a
  obtain ⟨z,b,hl,he,hb,h⟩ := minus_raw x.bits p.bits
  simp only [value_bits, Nat.size_eq_bits_len] at hl he hb h
  have d := h.left (number x)
  have f : Step (if b then eraseWord else under readWord eraseWord ;; trimMachine)
      (wrap z ++ number x,[]) (number (x%p),[]) (176*max x.size p.size+100) := by
    cases b with
    | true =>
      have hp := hb.mp rfl
      rw [Nat.mod_eq_of_lt hp]
      have drop := (eraseWord_step z).left (number x)
      simp only [List.nil_append] at drop
      exact drop.mono (by omega)
    | false =>
      have hp : p ≤ x := le_of_not_gt (fun q => Bool.false_ne_true (hb.mpr q))
      simp only [Ripple.digit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at he
      have hz : value z = x%p := by
        rw [Nat.mod_eq_sub_mod hp, Nat.mod_eq_of_lt (by omega : x-p < p)]
        omega
      have drop := (eraseWord_step x.bits).bury z
      simp only [List.append_nil, Nat.size_eq_bits_len] at drop
      have tr := trim_step z
      rw [hz] at tr
      exact (drop.seq tr).mono (by omega)
  exact (a.seq (d.seq (chooseR_step b f))).mono (by omega)

theorem sum_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.size_le.mp (le_max_left a.size b.size)
  have := Nat.size_le.mp (le_max_right a.size b.size)
  omega

def modAdd := natPlus ;; reduceOnce

theorem modAdd_step (x y p : ℕ) (hx : x < p) (hy : y < p) :
    Step modAdd (number x,number y ++ number p) (number ((x+y)%p),[]) (464*p.size+668) := by
  have h := (number_add x y).right (number p)
  simp only [List.nil_append] at h
  apply (h.seq (reduceOnce_step _ p (by omega))).mono
  have := sum_size x y
  have := Nat.size_le_size hx.le
  have := Nat.size_le_size hy.le
  omega

/-- Change the order on the second tape from y,p to p,y,p. -/
def prependMod := flip (under readWord dupWord ;; exchange)

theorem prependMod_step (x : Word) (y p : ℕ) :
    Step prependMod (x,number y ++ number p) (x,number p ++ (number y ++ number p))
      (176*p.size + 174*y.size + 181) := by
  have d := (dupWord_step p.bits).bury y.bits
  have e := (exchange_step y.bits p.bits).left (number p)
  simp only [number, List.append_assoc, Nat.size_eq_bits_len] at d e
  have a := (d.seq e).right x
  simp only [List.nil_append] at a
  exact a.flip.mono (by omega)

def modSub := prependMod ;; natPlus ;; nonnegSub ;; reduceOnce

theorem modSub_step (x y p : ℕ) (hx : x < p) (hy : y < p) :
    Step modSub (number x,number y ++ number p) (number ((x+p-y)%p),[]) (909*p.size+1009) := by
  have a := prependMod_step (number x) y p
  have b := (number_add x p).right (number y ++ number p)
  have c := (number_sub (x+p) y (by omega)).right (number p)
  simp only [List.nil_append] at b c
  apply (a.seq (b.seq (c.seq (reduceOnce_step _ p (by omega))))).mono
  have := Nat.size_le_size hx.le
  have := Nat.size_le_size hy.le
  have := sum_size x p
  have := Nat.size_le_size (Nat.sub_le (x+p) y)
  omega

def oneBits := push 0 false ;; push 0 true ;; push 0 true

theorem oneBits_step : Step oneBits ([],[]) (number 1,[]) 3 :=
  (Step.push ([],[]) false).seq ((Step.push _ true).seq (Step.push _ true))

def makeMod := under readWord oneBits ;; shiftUp ;; flip oneBits ;; natPlus

theorem makeMod_step (m : ℕ) :
    Step makeMod (unary m,[]) (number (2^m+1),[]) (305*m+464) := by
  have a := oneBits_step.bury (ticks m)
  simp only [List.append_nil, ticks_length] at a
  have b := shiftUp_step m (Nat.bits 1)
  rw [value_bits, mul_one, Nat.size_eq_bits_len, show Nat.size 1 = 1 by decide] at b
  have c := oneBits_step.flip.frame (number (2^m),[])
  simp only [join] at c
  have d := number_add (2^m) 1
  rw [Nat.size_pow, show Nat.size 1 = 1 by decide] at d
  apply (a.seq (b.seq (c.seq d))).mono
  omega

def keepMod := dupWord ;; under readWord makeMod

theorem keepMod_step (m : ℕ) :
    Step keepMod (unary m,[]) (unary m ++ number (2^m+1),[]) (481*m+555) := by
  have a := dupWord_step (ticks m)
  have b := (makeMod_step m).bury (ticks m)
  rw [ticks_length] at a b
  exact (a.seq b).mono (by omega)

/-- On input z ≤ 2^(2m), low and high chunks are both below 2^m+1. -/
def splitProduct := flip keepMod ;; cut ;; trimMachine ;;
  under readWord trimMachine ;; exchange ;; sendWord

def modulus (m : ℕ) := 2^m+1

theorem splitProduct_step (m z : ℕ) :
    Step splitProduct (number z,unary m)
      (number (z % 2^m),number (z / 2^m) ++ number (modulus m))
      (746*m+400*z.size+900) := by
  let a := padded m z.bits
  let b := z.bits.drop m
  have ha : a.length = m := padded_length _ _
  have hb : b.length ≤ z.size := by simp [b, Nat.size_eq_bits_len]
  have ea : value a = z % 2^m := by
    rw [padded_value, ← (split_digit m z.bits).1, value_bits]
  have eb : value b = z / 2^m := by
    rw [← (split_digit m z.bits).2, value_bits]
  have sa := word_size a
  have sb := word_size b
  rw [ha, ea] at sa
  rw [eb] at sb
  let p := number (modulus m)
  have r := (keepMod_step m).flip.frame (number z,[])
  simp only [join, List.append_nil] at r
  have s := (cut_step m z.bits).right p
  have t := (trim_step a).extend (wrap b) p
  have u := ((trim_step b).bury (value a).bits).right p
  have v := (exchange_step (value a).bits (value b).bits).right p
  have w := pass_step (value b).bits (number (value a)) p
  simp only [List.nil_append, Nat.size_eq_bits_len, ea, eb] at s t u v w
  apply (r.seq (s.seq (t.seq (u.seq (v.seq w))))).mono
  omega

theorem product_chunks (m z : ℕ) (hz : z ≤ 2^m*2^m) :
    z % 2^m < modulus m ∧ z / 2^m < modulus m ∧
    (z % 2^m + modulus m - z / 2^m) % modulus m = z % modulus m := by
  have ha := Nat.mod_lt z (show 0 < 2^m by positivity)
  have hb : z / 2^m < 2^m+1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    nlinarith [show 0 < 2^m by positivity]
  unfold modulus
  refine ⟨by omega, hb, ?_⟩
  have he : z % 2^m + (2^m+1) - z / 2^m + (2^m+1)*(z / 2^m) = z+(2^m+1) := by
    rw [Nat.add_mul, one_mul]
    have := Nat.mod_add_div z (2^m)
    omega
  rw [← Nat.add_mul_mod_self_left _ (2^m+1) (z / 2^m), he, Nat.add_mod_right]

def reduceProduct := splitProduct ;; modSub

theorem modulus_size (m : ℕ) : (modulus m).size ≤ m+2 := by
  rw [Nat.size_le, pow_add]
  unfold modulus
  have : 0 < 2^m := by positivity
  omega

theorem reduceProduct_step (m z : ℕ) (hz : z ≤ 2^m*2^m) :
    Step reduceProduct (number z,unary m) (number (z % modulus m),[])
      (2455*m+4127) := by
  obtain ⟨ha,hb,he⟩ := product_chunks m z hz
  have h := modSub_step _ _ _ ha hb
  rw [he] at h
  have hs := Nat.size_le_size hz
  rw [← pow_add, Nat.size_pow] at hs
  apply ((splitProduct_step m z).seq h).mono
  have := modulus_size m
  omega

/-- Twiddle multiplication uses a binary shift followed by a single reduction. -/
def twiddle := shiftUp ;; reduceProduct

theorem twiddle_step (m j x : ℕ) (hj : j ≤ m) (hx : x < modulus m) :
    Step twiddle (unary j ++ number x,unary m) (number (2^j*x % modulus m),[])
      (2627*m+4258) := by
  have hle : x ≤ 2^m := Nat.le_of_lt_succ hx
  have h := (shiftUp_step j x.bits).right (unary m)
  simp only [value_bits, Nat.size_eq_bits_len, List.nil_append] at h
  apply (h.seq (reduceProduct_step m _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj)
    hle))).mono
  have := Nat.size_le_size hle
  rw [Nat.size_pow] at this
  omega

end EntropyFiber.Multiply.Stack
