module

public import EntropyFiber.Multiply.Merge

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def doubleUnary := dupWord ;; concatWords

theorem doubleUnary_step (x : ℕ) :
    Step doubleUnary (unary x,[]) (unary (x+x),[]) (162*x+86) := by
  have h := (dupWord_step (ticks x)).seq (concat_step _ _)
  rw [← ticks_add, ticks_length] at h
  exact h.mono (by omega)

def sendHead := send readThree

theorem sendHead_step (k s m : ℕ) (x y : Word) :
    Step sendHead (header k s m ++ x,y) (x,header k s m ++ y) (58*(k+s+m)+88) := by
  have h := (header_read k s m).send_step.extend x y
  rw [header_len,List.nil_append,List.nil_append] at h
  exact h.mono (by omega)

/-- Prepare both child headers and the header required by the butterfly pass. -/
def childHeads := duplicate readThree ;; under readThree (eraseWord ;; push 0 false) ;;
  under readWord doubleUnary ;; duplicate readThree

theorem childHeads_step (k s m : ℕ) :
    Step childHeads (header k s m,[])
      (header k (s+s) m ++ (header k (s+s) m ++ header 0 s m),[])
      (1200*(k+s+m+1)) := by
  have a := (header_read k s m).duplicate_step
  have drop := (eraseWord_step (ticks k)).left (unary s ++ unary m)
  rw [List.nil_append] at drop
  have b := (header_read k s m).under_step (drop.seq (Step.push _ false))
  have c := ((doubleUnary_step s).bury (ticks k)).left (unary m ++ header 0 s m)
  have d := (header_read k (s+s) m).duplicate_step.left (header 0 s m)
  simp only [List.append_assoc, header_len, ticks_length] at a b c d
  unfold header unary at *
  simp only [List.append_assoc] at *
  exact (a.seq (b.seq (c.seq d))).mono (by omega)

def fftStart := pop 0 ;; sendHead ;; splitRows ;; flip childHeads ;; flip sendHead ;;
  push 1 false ;; push 0 true
def fftEnter := choose (discard readTwo ;; push 0 false) fftStart

def fftNext := under readRows (flip sendHead) ;; sendRows ;;
  flip (swapTop readRows readThree) ;; push 1 true ;; push 0 true
def fftResume := chooseR fftNext (flip sendHead ;; merge ;; push 0 false)

theorem fftLeaf_step (s m : ℕ) (l : List Word) :
    Step fftEnter (header 0 s m ++ rows l,[]) (tag false (rows l,[]))
      (60*(s+m+1)) := by
  have a := (readTwo_step (ticks s) (ticks m)).discard_step.left (rows l)
  simp only [List.length_append, Code.length_wrap, ticks_length, List.nil_append] at a
  have h := choose_step (z := discard readTwo ;; push 0 false) (o := fftStart)
    false (a.seq (Step.push _ false))
  exact h.mono (by omega)

theorem fftStart_step (k s m : ℕ) (e o : List Word) (he : e.length = o.length) :
    Step fftEnter (header (k+1) s m ++ rows (weave e o),[])
      (tag true (header k (s+s) m ++ (rows o ++ rows e),
        false :: (header k (s+s) m ++ header 0 s m)))
      (1600*(k+s+m+1)+84*(mass e+mass o)) := by
  have a := sendHead_step k s m (rows (weave e o)) []
  have b := (splitRows_step e o he).right (header k s m)
  have c := (childHeads_step k s m).flip.frame (rows o ++ rows e,[])
  have d := (sendHead_step k (s+s) m (header k (s+s) m ++ header 0 s m)
    (rows o ++ rows e)).flip
  simp only [join, Prod.swap, List.nil_append, List.append_nil] at a b c
  have h := (Step.pop _ false).seq (a.seq (b.seq (c.seq (d.seq
    ((Step.rightPush _ _ false).seq (Step.push _ true))))))
  unfold header
  rw [unary_succ]
  exact (choose_step (z := discard readTwo ;; push 0 false) (o := fftStart)
    true h).mono (by omega)

theorem fftNext_step (k s m : ℕ) (o e : List Word) :
    Step fftResume (rows o ++ rows e, false :: (header k (s+s) m ++ header 0 s m))
      (tag true (header k (s+s) m ++ rows e, true :: (header 0 s m ++ rows o)))
      (250*(k+s+m+1)+204*mass o) := by
  have a := (sendHead_step k (s+s) m (header 0 s m) (rows e)).flip.buryRows o
  have b := (sendRows_step o).extend (header k (s+s) m ++ rows e) (header 0 s m)
  have c := (swap_step (readRows_step o) (header_read 0 s m)).flip.frame
    (header k (s+s) m ++ rows e,[])
  simp only [join, Prod.swap, List.append_nil, List.nil_append, header_len] at b c
  have h := a.seq (b.seq (c.seq ((Step.rightPush _ _ true).seq (Step.push _ true))))
  apply (chooseR_step (z := fftNext) (o := flip sendHead ;; merge ;; push 0 false)
    false h).mono
  unfold mass
  omega

theorem fftFinish_step {m n : ℕ} (s : ℕ) (hs : s ≤ m)
    (e o : Fin n → RingAt m) (hj : s*n ≤ m) (hn : 0 < n) :
    Step fftResume (rows (vec e), true :: (header 0 s m ++ rows (vec o)))
      (tag false (rows (joined s e o),[])) (24000*(m+1)*n+120*(m+1)) := by
  have a := (sendHead_step 0 s m (rows (vec o)) (rows (vec e))).flip
  have h := a.seq ((merge_step s hs e o hj hn).seq (Step.push _ false))
  exact (chooseR_step (z := fftNext) (o := flip sendHead ;; merge ;; push 0 false)
    true h).mono (by omega)


def fftTime (k m : ℕ) := 50000*(k+1)*((m+1)*2^k)

theorem fftTime_succ (k s m u v w : ℕ) (hs : s ≤ m)
    (hu : u ≤ (2*m+4)*2^k+1) (hv : v ≤ (2*m+4)*2^k+1)
    (hw : w ≤ (2*m+4)*2^k+1) :
    1600*(k+s+m+1)+84*(u+v)+7+fftTime k m +
      (250*(k+s+m+1)+204*w+7+fftTime k m+
        (24000*(m+1)*2^k+120*(m+1)+7)) ≤ fftTime (k+1) m := by
  have hk : k < 2^k := Nat.lt_two_pow_self
  have hm := Nat.le_mul_of_pos_right m (by omega : 0 < 2^k)
  unfold fftTime
  rw [pow_succ]
  nlinarith

theorem fft_task {m k : ℕ} (s : ℕ) (a : Fin (2^k) → RingAt m) (hj : s*2^k ≤ 2*m) :
    Task fftEnter fftResume false (header k s m ++ rows (vec a),[])
      (rows (vec (fft s a)),[]) (fftTime k m) := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hj
    have h := Task.done (enter := fftEnter) (resume := fftResume) (b := false)
      (fftLeaf_step s m (vec a))
    apply h.mono
    simp only [fftTime, pow_zero]
    omega
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hj
    have hn : 0 < 2^k := by positivity
    have h : s*2^k ≤ m := by omega
    have hs := (Nat.le_mul_of_pos_right s hn).trans h
    have hc : (s+s)*2^k ≤ 2*m := by rw [Nat.add_mul]; omega
    let e := even a
    let o := odd a
    let ev := fft (s+s) e
    let od := fft (s+s) o
    have start := fftStart_step k s m (vec e) (vec o) (by simp [vec])
    have first := (ih (s+s) o hc).frame
      (rows (vec e),false :: (header k (s+s) m ++ header 0 s m))
    have middle := fftNext_step k s m (vec od) (vec e)
    have second := (ih (s+s) e hc).frame ([],true :: (header 0 s m ++ rows (vec od)))
    simp only [join,List.append_nil,List.nil_append,List.append_assoc] at first second
    have last := Task.done (enter := fftEnter) (resume := fftResume) (b := true)
      (fftFinish_step s hs ev od h hn)
    have next := Task.spawn (b := true) middle second last
    rw [fft_split,vec_split]
    exact (Task.spawn (b := false) start first next).mono
      (fftTime_succ k s m _ _ _ hs (vec_mass e) (vec_mass o) (vec_mass od))

/-- One finite program, independent of the depth, ring and input. -/
def fftCmd := drive fftEnter fftResume

theorem fftCmd_step {m k : ℕ} (s : ℕ) (a : Fin (2^k) → RingAt m)
    (hj : s*2^k ≤ 2*m) :
    Step fftCmd (header k s m ++ rows (vec a),[])
      (rows (vec (fft s a)),[]) (fftTime k m+2) :=
  (fft_task s a hj).run

end EntropyFiber.Multiply.Stack
