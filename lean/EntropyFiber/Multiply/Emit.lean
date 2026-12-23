module

public import EntropyFiber.Multiply.Tape

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

/-- Leave the loop guard in register 3 while a subroutine uses register 2. -/
def keep3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | i+3 => i+4

theorem keep3_inj : Function.Injective keep3 := by
  intro i j
  match i with
  | 0 | 1 | 2 | _+3 =>
    match j with
    | 0 | 1 | 2 | _+3 => simp [keep3]

def live (p : Deck) (k : Word) := Function.update (bank p k) 3 [true]

theorem live_graft (p : Deck) (k : Word) :
    graft keep3 (bank p k) (fun _ => [true]) = live p k := by
  funext i
  match i with
  | 0 => exact graft_apply keep3_inj _ _ 0
  | 1 => exact graft_apply keep3_inj _ _ 1
  | 2 => exact graft_apply keep3_inj _ _ 2
  | 3 =>
    have h : ¬∃ i, keep3 i = 3 := by
      rintro ⟨i,hi⟩
      match i with
      | 0 | 1 | 2 | _+3 => simp [keep3] at hi
    rw [graft, Function.extend_apply' _ _ _ h]
    rfl
  | i+4 => exact graft_apply keep3_inj (bank p k) (fun _ => [true]) (i+3)

theorem keep_live {c : Cmd} {x y : Deck} {k l : Word} {t : ℕ}
    (h : Runs c (bank x k) t (bank y l)) :
    Runs (c.rename keep3) (live x k) t (live y l) := by
  simpa only [live_graft] using h.rename keep3_inj (fun _ => [true])

theorem Read.stash_more {r : Cmd} {v : Word} {t : ℕ} (h : Read r v t) (x y k : Word) :
    Runs (stash r) (bank (v ++ x,y) k) t (bank (x,y) (v.reverse ++ k)) := by
  have e := relabel (Equiv.swap 1 2) (Step.lift h (x,k) y)
  simpa only [join, bank_rotate, stash, List.nil_append] using e

/-- The body produces one complete record per iteration, or a stop bit. -/
def emitBody (p r : Cmd) : Cmd :=
  (p.rename liftPort).rename keep3 ;;
    branch 0 skip (pop 0 ;; pop 3) (pop 0 ;; (stash r).rename keep3)

def emit (p r : Cmd) := push 3 true ;; loop 3 (emitBody p r) ;; drain 2 0

inductive Stream (p r : Cmd) : Deck → Deck → Word → ℕ → Prop
  | stop {x y t} (h : Step p x (tag false y) t) : Stream p r x y [] (t+5)
  | more {x y z v w t u n} (h : Step p x (tag true (v ++ y.1,y.2)) t)
      (read : Read r v u) (tail : Stream p r y z w n) :
      Stream p r x z (v ++ w) (t+u+3+n)

theorem stop_live (p : Deck) (k : Word) : Runs (pop 3) (live p k) 1 (bank p k) := by
  have e := Runs.pop (r := 3) (σ := live p k)
  have h : (bank p k) 3 = [] := rfl
  simp only [live, Function.update_self, List.tail_cons, Function.update_idem] at e
  exact e.congr (by rw [← h, Function.update_eq_self])

theorem live_pop (p : Deck) (k : Word) (b : Bool) :
    Runs (pop 0) (live (tag b p) k) 1 (live p k) := by
  have e := Runs.pop (r := 0) (σ := bank (tag b p) k)
  simp [tag] at e
  exact keep_live e

theorem Stream.loop_runs {p r : Cmd} {x y : Deck} {w : Word} {t : ℕ}
    (h : Stream p r x y w t) (f : Deck) (k : Word) :
    Runs (loop 3 (emitBody p r)) (live (join x f) k) t
      (bank (join y f) (w.reverse ++ k)) := by
  induction h generalizing k with
  | @stop x y t h =>
    have a := keep_live (h.lift f k)
    have b : Runs (branch 0 skip (pop 0 ;; pop 3) (pop 0 ;; (stash r).rename keep3))
        (live (tag false (join y f)) k) 3 (bank (join y f) k) := by
      apply Runs.branch (T := 2)
      exact (live_pop _ _ false).seq (stop_live _ _)
    exact (Runs.again (by simp [live]) (a.seq b) (Runs.done rfl)).mono (by omega)
  | @more x y z v w t u n h hr tail ih =>
    have a := keep_live (h.lift f k)
    let m := (v ++ (join y f).1,(join y f).2)
    have b : Runs (branch 0 skip (pop 0 ;; pop 3) (pop 0 ;; (stash r).rename keep3))
        (live (tag true m) k) (1+u+1) (live (join y f) (v.reverse ++ k)) := by
      apply Runs.branch (T := 1+u)
      exact (live_pop m k true).seq (keep_live (hr.stash_more _ _ _))
    have he : join (tag true (v ++ y.1,y.2)) f = tag true m := by
      simp [join, m, tag, List.append_assoc]
    rw [he] at a
    rw [List.reverse_append, List.append_assoc]
    exact (Runs.again (by simp [live]) (a.seq b) (ih (v.reverse ++ k))).mono (by omega)

theorem Stream.run {p r : Cmd} {x y : Deck} {w : Word} {t : ℕ}
    (h : Stream p r x y w t) :
    Step (emit p r) x (w ++ y.1,y.2) (t+4*w.length+2) := by
  intro f
  have a : Runs (push 3 true) (bank (join x f)) 1 (live (join x f) []) := Runs.push
  have b := h.loop_runs f []
  rw [List.append_nil] at b
  have d := drain_runs (a := 2) (b := 0) (by decide) (bank (join y f) w.reverse)
  simp only [bank_two, bank_zero, put_two, put_zero, List.length_reverse, List.reverse_reverse] at d
  simp only [join, List.append_assoc] at a b d ⊢
  exact (a.seq (b.seq d)).mono (by omega)

end EntropyFiber.Multiply.Stack
