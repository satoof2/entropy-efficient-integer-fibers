module

public import EntropyFiber.Multiply.Stack

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

/-- A prefix reader deposits the reversed bits on the other tape. -/
def Read (p : Cmd) (w : Word) (t : ℕ) := Step p (w,[]) ([],w.reverse) t

namespace Step
variable {c : Cmd} {t : ℕ} {a b x y : Word}

theorem extend (h : Step c (a,b) (x,y) t) (u v : Word) :
    Step c (a ++ u, b ++ v) (x ++ u, y ++ v) t := h.frame (u,v)

theorem rightPush (x y : Word) (b : Bool) :
    Step (.push 1 b) (x,y) (x,b::y) 1 := by
  intro f
  simpa [join] using (Runs.push (r := 1) (a := b) (σ := bank (join (x,y) f)))

theorem rightPop (x y : Word) (b : Bool) :
    Step (.pop 1) (x,b::y) (x,y) 1 := by
  intro f
  simpa [join] using (Runs.pop (r := 1) (σ := bank (join (x,b::y) f)))

end Step

def readBitCmd := choose (.push 1 false) (.push 1 true)

theorem read_bit (b : Bool) : Read readBitCmd [b] 3 := by
  have h : Step (if b then Cmd.push 1 true else Cmd.push 1 false) ([],[]) ([],[b]) 1 := by
    cases b <;> exact Step.rightPush _ _ _
  exact choose_step b h

namespace Read
variable {c d : Cmd} {t u : ℕ} {a b : Word}

theorem mono (h : Read c a t) (le : t ≤ u) : Read c a u := Step.mono h le

theorem prefixRun (h : Read c a t) (x y : Word) :
    Step c (a ++ x,y) (x,a.reverse ++ y) t := Step.extend h x y

theorem seq (h : Read c a t) (g : Read d b u) :
    Read (c ;; d) (a ++ b) (t+u) := by
  have z := h.prefixRun b []
  rw [List.append_nil] at z
  rw [Read, List.reverse_append]
  have v := g.prefixRun [] a.reverse
  rw [List.append_nil] at v
  exact z.seq v

end Read

/-- A list contains a continuation bit before every encoded entry and a final zero. -/
def series {α : Type*} (enc : α → Word) : List α → Word
  | [] => [false]
  | x::xs => true :: (enc x ++ series enc xs)

theorem series_wrap (xs : Word) : series (fun b => [b]) xs = Code.wrap xs := by
  induction xs <;> simp_all [series, Code.wrap]

def scanBody (p : Cmd) := choose (push 1 false ;; push 0 false)
  (push 1 true ;; p ;; push 0 true)

def scan (p : Cmd) := iterate (scanBody p)

theorem scan_task {α : Type*} {enc : α → Word} {p : Cmd} (C : ℕ)
    (h : ∀ x, Read p (enc x) (C * (enc x).length)) (xs : List α) (k : Word) :
    Task (scanBody p) (.push 0 false) false (series enc xs,k)
      ([],(series enc xs).reverse ++ k) ((C+20)*(series enc xs).length) := by
  induction xs generalizing k with
  | nil =>
    have a := (Step.rightPush [] k false).seq (Step.push _ false)
    have b : Step (scanBody p) ([false],k) (tag false ([],false::k)) 4 :=
      choose_step (x := ([],k)) false a
    apply (tail_done b).mono
    simp [series]
  | cons x xs ih =>
    let w := series enc xs
    have a := (Step.rightPush (enc x ++ w) k true).seq
      (((h x).prefixRun w (true::k)).seq (Step.push _ true))
    have b : Step (scanBody p) (series enc (x::xs),k)
        (tag true (w,(enc x).reverse ++ true::k)) (1+(C*(enc x).length+1)+2) :=
      choose_step (x := (enc x ++ w,k)) true a
    have z := tail_next b (ih ((enc x).reverse ++ true::k))
    rw [show (series enc (x::xs)).reverse ++ k =
        w.reverse ++ ((enc x).reverse ++ true::k) by
      simp [w, series, List.reverse_cons, List.reverse_append, List.append_assoc]]
    apply z.mono
    simp only [series, List.length_cons, List.length_append]
    nlinarith

theorem scan_read {α : Type*} {enc : α → Word} {p : Cmd} (C : ℕ)
    (h : ∀ x, Read p (enc x) (C * (enc x).length)) (xs : List α) :
    Read (scan p) (series enc xs) ((C+22)*(series enc xs).length) := by
  have a := (scan_task C h xs []).run
  rw [List.append_nil] at a
  apply a.mono
  have hl : 0 < (series enc xs).length := by cases xs <;> simp [series]
  nlinarith

def readWord := scan readBitCmd

theorem read_word (x : Word) : Read readWord (Code.wrap x) (25*(Code.wrap x).length) := by
  rw [← series_wrap]
  exact scan_read (enc := fun b => [b]) 3 read_bit x

def stash (r : Cmd) := (r.rename liftPort).rename (Equiv.swap 1 2)
def under (r c : Cmd) := stash r ;; c.rename liftPort ;; drain 2 0
def send (r : Cmd) := stash r ;; drain 2 1
def discard (r : Cmd) := stash r ;; clear 2

theorem bank_rotate (a b k : Word) :
    bank (a,b) k ∘ (Equiv.swap 1 2).symm = bank (a,k) b := by
  funext i
  match i with
  | 0 => rfl
  | 1 | 2 => simp
  | i+3 =>
    simp [Equiv.swap_apply_of_ne_of_ne (by omega : i+3 ≠ 1) (by omega : i+3 ≠ 2)]
    rfl

namespace Read
variable {r c : Cmd} {x : Word} {t u : ℕ}

theorem stash_runs (h : Read r x t) (a b : Word) :
    Runs (stash r) (bank (x ++ a,b)) t (bank (a,b) x.reverse) := by
  have e := relabel (Equiv.swap 1 2) (Step.lift h (a,[]) b)
  simpa only [join, bank_rotate, stash, List.nil_append, List.append_nil] using e

theorem under_step (h : Read r x t) {a b d e : Word} (g : Step c (a,b) (d,e) u) :
    Step (under r c) (x ++ a,b) (x ++ d,e) (t+(u+(4*x.length+1))) := by
  intro f
  have s := h.stash_runs (a ++ f.1) (b ++ f.2)
  have body := g.lift f x.reverse
  have z := drain_runs (a := 2) (b := 0) (by decide) (bank (join (d,e) f) x.reverse)
  simp [join] at z
  simpa [join, under, List.append_assoc] using s.seq (body.seq z)

theorem send_step (h : Read r x t) :
    Step (send r) (x,[]) ([],x) (t+(4*x.length+1)) := by
  intro f
  have d := drain_runs (a := 2) (b := 1) (by decide) (bank f x.reverse)
  simp at d
  simpa [join, send] using (h.stash_runs f.1 f.2).seq d

theorem discard_step (h : Read r x t) :
    Step (discard r) (x,[]) ([],[]) (t+(2*x.length+1)) := by
  intro f
  have d := clear_runs 2 (bank f x.reverse)
  simp at d
  simpa [join, discard] using (h.stash_runs f.1 f.2).seq d

end Read
/-- Restore a saved region onto both tapes. -/
def fanBody (b : Bool) := pop 2 ;; push 0 b ;; push 1 b
def fan := loop 2 (branch 2 skip (fanBody false) (fanBody true))

theorem fan_runs (x y k : Word) :
    Runs fan (bank (x,y) k) (5*k.length+1) (bank (k.reverse ++ x,k.reverse ++ y)) := by
  induction k generalizing x y with
  | nil => simpa [fan] using (Runs.done (σ := bank (x,y) []) (r := 2)
      (c := branch 2 skip (fanBody false) (fanBody true)) rfl)
  | cons b k ih =>
    have body : Runs (branch 2 skip (fanBody false) (fanBody true)) (bank (x,y) (b::k)) 4
        (bank (b::x,b::y) k) := by
      apply Runs.branch (T := 3)
      have e := (Runs.pop (r := 2) (σ := bank (x,y) (b::k))).seq
        ((Runs.push (r := 0) (a := b)).seq (Runs.push (r := 1) (a := b)))
      cases b <;> simpa [select, fanBody] using e
    refine (Runs.again (by simp) body (ih (b::x) (b::y))).mono ?_ |>.congr ?_
    · simp only [List.length_cons]; omega
    · simp [List.reverse_cons, List.append_assoc]

def fork (r : Cmd) := stash r ;; fan

theorem Read.fork_step {r : Cmd} {x : Word} {t : ℕ} (h : Read r x t) :
    Step (fork r) (x,[]) (x,x) (t+(5*x.length+1)) := by
  intro f
  simpa [fork, join] using (h.stash_runs f.1 f.2).seq (fan_runs f.1 f.2 x.reverse)

def swapTop (r s : Cmd) := send r ;; under s (flip (send r))

theorem swap_step {r s : Cmd} {x y : Word} {t u : ℕ} (a : Read r x t) (b : Read s y u) :
    Step (swapTop r s) (x ++ y,[]) (y ++ x,[]) (2*t+u+8*x.length+4*y.length+3) := by
  have p := a.send_step.extend y []
  have q := b.under_step (a.send_step.flip)
  simp only [List.nil_append, List.append_nil] at p q
  exact (p.seq q).mono (by omega)

end EntropyFiber.Multiply.Stack
