module

public import EntropyFiber.Multiply.Rows

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

abbrev RingAt (m : ℕ) := ZMod (modulus m)
instance modulus_neZero (m : ℕ) : NeZero (modulus m) := ⟨Nat.succ_ne_zero _⟩

def coeff {m : ℕ} (a : RingAt m) := a.val.bits
def field {m : ℕ} (a : RingAt m) := wrap (coeff a)

theorem coeff_len {m : ℕ} (a : RingAt m) : (coeff a).length ≤ m+1 := by
  rw [coeff, Nat.size_eq_bits_len]
  have h := Nat.size_le_size (show a.val ≤ 2^m from Nat.le_of_lt_succ a.val_lt)
  rwa [Nat.size_pow] at h

theorem sub_val {m : ℕ} (a b : RingAt m) :
    (a-b).val = (a.val+modulus m-b.val) % modulus m := by
  have h : b.val ≤ a.val + modulus m := by have := b.val_lt; omega
  rw [← ZMod.val_natCast, Nat.cast_sub h, Nat.cast_add,
    ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

theorem twiddle_val {m : ℕ} (j : ℕ) (b : RingAt m) :
    ((2:RingAt m)^j*b).val = (2^j*b.val) % modulus m := by
  rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]

def combine {m : ℕ} (sub : Bool) (j : ℕ) (e o : RingAt m) : RingAt m :=
  if sub then e - 2^j*o else e + 2^j*o

def ringOp (sub : Bool) := if sub then modSub else modAdd

theorem ringOp_step {m : ℕ} (sub : Bool) (x y : RingAt m) :
    Step (ringOp sub) (field x, field y ++ number (modulus m))
      (field (if sub then x-y else x+y),[]) (909*m+2827) := by
  have hm := modulus_size m
  cases sub with
  | false =>
    have h := modAdd_step _ _ _ x.val_lt y.val_lt
    rw [← ZMod.val_add] at h
    exact h.mono (by omega)
  | true =>
    have h := modSub_step _ _ _ x.val_lt y.val_lt
    rw [← sub_val] at h
    exact h.mono (by omega)

/-- One output of a butterfly. The twiddle exponent and the ring width are unary. -/
def cell (sub : Bool) :=
  flip keepMod ;; twiddle ;; flip sendWord ;; exchange ;; flip (ringOp sub) ;; flip sendWord

theorem cell_step {m : ℕ} (sub : Bool) (j : ℕ) (hj : j ≤ m) (e o : RingAt m) :
    Step (cell sub) (unary j ++ field o, unary m ++ field e)
      (field (combine sub j e o),[]) (4400*m+8500) := by
  let t := (2:RingAt m)^j * o
  let r := combine sub j e o
  have a := (keepMod_step m).flip.frame (unary j ++ field o,field e)
  simp only [join, Prod.swap, List.append_assoc, List.nil_append] at a
  have b := (twiddle_step m j o.val hj o.val_lt).right (number (modulus m) ++ field e)
  rw [← twiddle_val] at b
  simp only [List.nil_append] at b
  have c := passR_step (modulus m).bits (field e) (field t)
  have d := (exchange_step (modulus m).bits (coeff t)).right (field e)
  have f := (sendWord_step (coeff r)).flip
  simp only [List.nil_append] at d
  have op := (ringOp_step sub e t).flip
  apply (a.seq (b.seq (c.seq (d.seq (op.seq f))))).mono
  have hp := modulus_size m
  rw [Nat.size_eq_bits_len]
  have := coeff_len t
  have := coeff_len r
  omega

def header (j s m : ℕ) := unary j ++ (unary s ++ unary m)

def readTwo := readWord ;; readWord
def readThree := readWord ;; readTwo

theorem readTwo_step (x y : Word) :
    Read readTwo (wrap x ++ wrap y) (50*(x.length+y.length)+50) := by
  have a := (read_word x).seq (read_word y)
  simp only [Code.length_wrap] at a
  exact a.mono (by omega)

theorem header_read (j s m : ℕ) :
    Read readThree (header j s m) (50*(j+s+m)+75) := by
  have a := (read_word (ticks j)).seq (readTwo_step (ticks s) (ticks m))
  simp only [Code.length_wrap, ticks_length] at a
  exact a.mono (by omega)

theorem header_len (j s m : ℕ) : (header j s m).length = 2*(j+s+m)+3 := by
  simp only [header, List.length_append, unary_len]
  omega

def advance := under readWord dupWord ;; concatWords

theorem advance_step (j s m : ℕ) :
    Step advance (header j s m,[]) (header (j+s) s m,[]) (102*j+118*s+116) := by
  have a := ((dupWord_step (ticks s)).bury (ticks j)).left (unary m)
  have b := (concat_step (ticks j) (ticks s)).left (unary s ++ unary m)
  rw [← ticks_add] at b
  simp only [unary, List.append_assoc, ticks_length] at a b
  unfold header unary
  exact (a.seq b).mono (by omega)

def clearHeader := eraseWord ;; eraseWord ;; eraseWord

theorem clearHeader_step (j s m : ℕ) :
    Step clearHeader (header j s m,[]) ([],[]) (54*(j+s+m)+84) := by
  have a := (eraseWord_step (ticks j)).left (unary s ++ unary m)
  have b := (eraseWord_step (ticks s)).left (unary m)
  have c := eraseWord_step (ticks m)
  simp only [List.nil_append, ticks_length] at a b c
  exact (a.seq (b.seq c)).mono (by omega)

def layout := fork readWord ;;
  under readWord (under readWord (under readWord (pop 0) ;; dupWord)) ;;
  swapTop readThree readTwo

theorem layout_step {m : ℕ} (j s : ℕ) (hj : j ≤ m) (hs : s ≤ m) (e o : RingAt m) :
    Step layout (header j s m ++ (true :: field e),field o)
      ((unary m ++ field e) ++ header j s m,unary j ++ field o) (870*m+700) := by
  have a := (read_word (ticks j)).fork_step.extend
    (unary s ++ (unary m ++ (true :: field e))) (field o)
  have b := ((Step.pop (field e,[]) true).bury (ticks m))
  have c := (dupWord_step (ticks m)).left (field e)
  simp only [List.append_assoc] at b c
  have d := (((b.seq c).bury (ticks s)).bury (ticks j)).right (unary j ++ field o)
  have g := (swap_step (header_read j s m) (readTwo_step (ticks m) (coeff e))).right
    (unary j ++ field o)
  simp only [header_len, List.length_append, Code.length_wrap, ticks_length, List.nil_append] at g
  simp only [header, field, unary, List.append_assoc, List.nil_append, ticks_length, Code.length_wrap] at a d g ⊢
  apply (a.seq (d.seq g)).mono
  have := coeff_len e
  omega

def joinCell (sub : Bool) := layout ;; flip (cell sub) ;; advance ;; flip sendWord

theorem joinCell_step {m : ℕ} (sub : Bool) (j s : ℕ) (hj : j ≤ m) (hs : s ≤ m)
    (e o : RingAt m) :
    Step (joinCell sub) (header j s m ++ (true :: field e),field o)
      (field (combine sub j e o) ++ header (j+s) s m,[]) (5600*m+9500) := by
  have a := (cell_step sub j hj e o).flip.frame (header j s m,[])
  simp only [join, Prod.swap, List.nil_append, List.append_nil] at a
  have b := (advance_step j s m).right (field (combine sub j e o))
  simp only [List.nil_append] at b
  have c := passR_step (coeff (combine sub j e o)) [] (header (j+s) s m)
  rw [List.append_nil] at c
  apply ((layout_step j s hj hs e o).seq (a.seq (b.seq c))).mono
  have := coeff_len (combine sub j e o)
  omega

def mergeBody (sub : Bool) := chooseR (clearHeader ;; push 0 false)
  (joinCell sub ;; push 0 true ;; push 0 true)
def mergeHalf (sub : Bool) := emit (mergeBody sub) recordRead

def vec {m n : ℕ} (a : Fin n → RingAt m) : List Word := List.ofFn fun i => coeff (a i)

@[simp] theorem vec_nil {m : ℕ} (a : Fin 0 → RingAt m) : vec a = [] := rfl

theorem vec_cons {m n : ℕ} (a : Fin (n+1) → RingAt m) :
    vec a = coeff (a 0) :: vec (fun i : Fin n => a i.succ) := List.ofFn_succ

theorem vec_mass {m n : ℕ} (a : Fin n → RingAt m) :
    mass (vec a) ≤ (2*m+4)*n+1 := by
  have h : ∀ x ∈ vec a, x.length ≤ m+1 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact coeff_len _
  have ht := mass_le _ _ h
  rw [show (vec a).length = n by simp [vec]] at ht
  nlinarith

def wave {m n : ℕ} (sub : Bool) (j s : ℕ) (e o : Fin n → RingAt m) :=
  fun i : Fin n => combine sub (j+s*i.val) (e i) (o i)

theorem wave_cons {m n : ℕ} (sub : Bool) (j s : ℕ) (e o : Fin (n+1) → RingAt m) :
    vec (wave sub j s e o) =
      coeff (combine sub j (e 0) (o 0)) ::
        vec (wave sub (j+s) s (fun i : Fin n => e i.succ) (fun i : Fin n => o i.succ)) := by
  rw [vec_cons]
  simp only [wave, Fin.val_zero, mul_zero, add_zero, Fin.val_succ, mul_add, mul_one]
  congr 2
  funext i
  rw [show j+(s*i.val+s) = j+s+s*i.val by omega]
  rfl

theorem merge_trace {m n : ℕ} (sub : Bool) (s : ℕ) (hs : s ≤ m) (j : ℕ)
    (e o : Fin n → RingAt m) (hj : j+s*n ≤ m) :
    Emits (mergeBody sub) recordRead (header j s m ++ rows (vec e),rows (vec o))
      ([false],[]) (recordBits (vec (wave sub j s e o))) ((5700*m+9700)*n + (162*m+92)) := by
  induction n generalizing j with
  | zero =>
    have a := (clearHeader_step j s m).left [false]
    rw [List.nil_append] at a
    have h : Step (mergeBody sub) (header j s m ++ rows (vec e),rows (vec o))
        (tag false ([false],[])) (54*(j+s+m)+84+1+2) :=
      chooseR_step (x := header j s m ++ [false]) (y := []) false
        (a.seq (Step.push _ false))
    apply (Emits.stop (r := recordRead) h).mono
    omega
  | succ n ih =>
    rw [Nat.mul_succ] at hj
    let e' := fun i : Fin n => e i.succ
    let o' := fun i : Fin n => o i.succ
    let a := combine sub j (e 0) (o 0)
    have z := ih (j+s) e' o' (by omega)
    have cellRun := (joinCell_step sub j s (by omega) hs (e 0) (o 0)).extend
      (rows (vec e')) (rows (vec o'))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at cellRun
    have h : Step (mergeBody sub) (header j s m ++ rows (vec e),rows (vec o))
        (tag true ((true :: wrap (coeff a)) ++ (header (j+s) s m ++ rows (vec e')), rows (vec o')))
        (5600*m+9500+(1+1)+2) := by
      rw [vec_cons e, vec_cons o, rows_cons, rows_cons]
      exact chooseR_step true (cellRun.seq ((Step.push _ true).seq (Step.push _ true)))
    have rr := Emits.more h (recordRead_step (coeff a)) z
    rw [wave_cons]
    change Emits _ _ _ _ ((true :: wrap (coeff a)) ++ recordBits (vec (wave sub (j+s) s e' o'))) _
    apply rr.mono
    rw [Code.length_wrap, Nat.mul_succ (5700*m+9700) n]
    have := coeff_len a
    omega

theorem mergeHalf_step {m n : ℕ} (sub : Bool) (s : ℕ) (hs : s ≤ m)
    (e o : Fin n → RingAt m) (hj : s*n ≤ m) :
    Step (mergeHalf sub) (header 0 s m ++ rows (vec e),rows (vec o))
      (rows (vec (wave sub 0 s e o)),[]) ((5708*m+9716)*n+(162*m+94)) := by
  have h := (merge_trace sub s hs 0 e o (by omega)).run
  simp only [recordBits_end] at h
  apply h.mono
  have a := recordBits_length (vec (wave sub 0 s e o))
  have b := vec_mass (wave sub 0 s e o)
  nlinarith

end EntropyFiber.Multiply.Stack
