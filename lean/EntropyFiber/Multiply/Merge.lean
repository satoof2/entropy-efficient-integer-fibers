module

public import EntropyFiber.Multiply.Butterfly

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

def duplicate (r : Cmd) := fork r ;; flip (send r)

theorem Read.duplicate_step {r : Cmd} {x : Word} {t : ℕ} (h : Read r x t) :
    Step (duplicate r) (x,[]) (x++x,[]) (2*t+9*x.length+2) := by
  have a := h.send_step.flip.frame (x,[])
  simp only [join, List.append_nil] at a
  exact (h.fork_step.seq a).mono (by omega)

def duplicatePair := duplicate (readThree ;; readRows) ;; flip dupRows

theorem duplicatePair_step (j s m : ℕ) (x y : List Word) :
    Step duplicatePair (header j s m ++ rows x, rows y)
      ((header j s m ++ rows x) ++ (header j s m ++ rows x),rows y ++ rows y)
      (118*(j+s+m)+103*(mass x+mass y)+181) := by
  let l := header j s m ++ rows x
  have a := ((header_read j s m).seq (readRows_step x)).duplicate_step.right (rows y)
  have b := (dupRows_step y).flip.frame (l++l,[])
  simp only [join, Prod.swap, List.append_nil, List.nil_append] at b
  rw [List.nil_append, List.length_append, header_len] at a
  apply (a.seq b).mono
  unfold mass; omega

def merge := duplicatePair ;; mergeHalf false ;; under readRows (mergeHalf true) ;; appendRows

def joined {m n : ℕ} (s : ℕ) (e o : Fin n → RingAt m) :=
  vec (wave false 0 s e o) ++ vec (wave true 0 s e o)

theorem merge_step {m n : ℕ} (s : ℕ) (hs : s ≤ m)
    (e o : Fin n → RingAt m) (hj : s*n ≤ m) (hn : 0 < n) :
    Step merge (header 0 s m ++ rows (vec e),rows (vec o))
      (rows (joined s e o),[]) (24000*(m+1)*n) := by
  have a := duplicatePair_step 0 s m (vec e) (vec o)
  have b := (mergeHalf_step false s hs e o hj).extend
    (header 0 s m ++ rows (vec e)) (rows (vec o))
  have c := (mergeHalf_step true s hs e o hj).buryRows (vec (wave false 0 s e o))
  simp only [List.nil_append] at b
  apply (a.seq (b.seq (c.seq (appendRows_step _ _)))).mono
  have := vec_mass e
  have := vec_mass o
  have := vec_mass (wave false 0 s e o)
  nlinarith [Nat.le_mul_of_pos_right m hn]

theorem weave_ofFn {α : Type*} {n k : ℕ} (h : n = 2*k) (v : Fin n → α) :
    List.ofFn v = weave
      (List.ofFn fun i : Fin k => v ⟨2*i.val, by omega⟩)
      (List.ofFn fun i : Fin k => v ⟨2*i.val+1, by omega⟩) := by
  induction k generalizing n with
  | zero => subst n; rfl
  | succ k ih =>
    obtain ⟨l,hl⟩ : ∃ l, n = l+2 := ⟨n-2,by omega⟩
    subst hl
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (n := k), List.ofFn_succ (n := k), weave]
    rw [ih (n := l) (by omega)]
    simp only [Fin.val_zero, Fin.val_succ, Nat.mul_zero, Nat.mul_succ]
    congr 3

theorem halve_ofFn {α : Type*} {n k : ℕ} (h : n = 2*k) (v : Fin n → α) :
    List.ofFn v =
      (List.ofFn fun i : Fin k => v ⟨i.val, by omega⟩) ++
      (List.ofFn fun i : Fin k => v ⟨k+i.val, by omega⟩) := by
  have he : n = k+k := by omega
  subst he
  rw [List.ofFn_add]
  rfl

def even {α : Type*} {k : ℕ} (a : Fin (2^(k+1)) → α) : Fin (2^k) → α :=
  fun i => a ⟨2*i.val, by rw [pow_succ]; omega⟩
def odd {α : Type*} {k : ℕ} (a : Fin (2^(k+1)) → α) : Fin (2^k) → α :=
  fun i => a ⟨2*i.val+1, by rw [pow_succ]; omega⟩

theorem vec_split {m k : ℕ} (a : Fin (2^(k+1)) → RingAt m) :
    vec a = weave (vec (even a)) (vec (odd a)) :=
  weave_ofFn (k := 2^k) (by rw [pow_succ,Nat.mul_comm]) (fun i => coeff (a i))

def fft {m k : ℕ} (s : ℕ) (a : Fin (2^k) → RingAt m) :=
  radix k ((2 : RingAt m)^s) a

theorem fft_split {m k : ℕ} (s : ℕ) (a : Fin (2^(k+1)) → RingAt m) :
    vec (fft s a) = joined s (fft (s+s) (even a)) (fft (s+s) (odd a)) := by
  unfold vec joined
  rw [halve_ofFn (k := 2^k) (by rw [pow_succ, Nat.mul_comm])]
  unfold vec
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp only [fft, radix, i.isLt, ↓reduceDIte, wave, combine, zero_add,
      ← pow_mul, Nat.mul_two, Bool.false_eq_true, ↓reduceIte]
    rfl
  · apply congrArg List.ofFn
    funext i
    have h : ¬ 2^k+i.val < 2^k := by omega
    simp only [fft, radix, h, ↓reduceDIte, wave, combine, zero_add,
      ← pow_mul, Nat.mul_two, ↓reduceIte, Nat.add_sub_cancel_left]
    rfl


end EntropyFiber.Multiply.Stack
