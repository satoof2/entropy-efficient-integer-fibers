module

public import EntropyFiber.Multiply.Pair

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

abbrev Word := List Bool
abbrev Deck := Word × Word

/-- The first two stacks carry the arguments. All higher stacks are local to a call. -/
def bank (p : Deck) (k : Word := []) : Store
  | 0 => p.1
  | 1 => p.2
  | 2 => k
  | _ => []

@[simp] theorem bank_zero (p : Deck) (k : Word) : bank p k 0 = p.1 := rfl
@[simp] theorem bank_one (p : Deck) (k : Word) : bank p k 1 = p.2 := rfl
@[simp] theorem bank_two (p : Deck) (k : Word) : bank p k 2 = k := rfl
@[simp] theorem put_zero (p : Deck) (k a : Word) :
    Function.update (bank p k) 0 a = bank (a,p.2) k := by
  funext r
  match r with
  | 0 | 1 | 2 | _+3 => rfl

@[simp] theorem put_one (p : Deck) (k a : Word) :
    Function.update (bank p k) 1 a = bank (p.1,a) k := by
  funext r
  match r with
  | 0 | 1 | 2 | _+3 => rfl

@[simp] theorem put_two (p : Deck) (k a : Word) :
    Function.update (bank p k) 2 a = bank p a := by
  funext r
  match r with
  | 0 | 1 | 2 | _+3 => rfl

def join (x f : Deck) : Deck := (x.1 ++ f.1, x.2 ++ f.2)
def tag (b : Bool) (x : Deck) : Deck := (b :: x.1, x.2)

theorem join_assoc (x y z : Deck) : join (join x y) z = join x (join y z) := by
  simp [join, List.append_assoc]

/-- Work only at the top of each argument. In particular a child cannot see the
parent's pending data. Both auxiliary space and running time are accounted for. -/
def Step (p : Cmd) (x y : Deck) (t : ℕ) : Prop :=
  ∀ f, Runs p (bank (join x f)) t (bank (join y f))

namespace Step
variable {p q : Cmd} {x y z : Deck} {t u : ℕ}

theorem mono (h : Step p x y t) (le : t ≤ u) : Step p x y u :=
  fun f => (h f).mono le

theorem seq (h : Step p x y t) (g : Step q y z u) : Step (p ;; q) x z (t+u) :=
  fun f => (h f).seq (g f)

theorem frame (h : Step p x y t) (a : Deck) : Step p (join x a) (join y a) t := by
  intro f
  rw [join_assoc, join_assoc]
  exact h _

theorem closed (h : Step p x y t) : Runs p (bank x) t (bank y) := by
  simpa [join] using h ([],[])

theorem skip (x : Deck) : Step .skip x x 0 := fun _ => Runs.skip

theorem push (x : Deck) (b : Bool) : Step (.push 0 b) x (tag b x) 1 := by
  intro f
  simpa [join, tag] using (Runs.push (r := 0) (a := b) (σ := bank (join x f)))

theorem pop (x : Deck) (b : Bool) : Step (.pop 0) (tag b x) x 1 := by
  intro f
  simpa [join, tag] using (Runs.pop (r := 0) (σ := bank (join (tag b x) f)))

end Step

/-- Reserve register 2 for live return addresses. -/
def liftPort : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i+2 => i+3

theorem lift_inj : Function.Injective liftPort := by
  intro i j
  match i with
  | 0 | 1 | _+2 =>
    match j with
    | 0 | 1 | _+2 => simp [liftPort]

theorem bank_graft (p q : Deck) (k : Word) :
    graft liftPort (bank p) (bank q k) = bank p k := by
  funext i
  match i with
  | 0 => exact graft_apply lift_inj (bank p) (bank q k) 0
  | 1 => exact graft_apply lift_inj (bank p) (bank q k) 1
  | 2 =>
    have h : ¬∃ i, liftPort i = 2 := by
      rintro ⟨i,hi⟩
      match i with
      | 0 | 1 | _+2 => simp [liftPort] at hi
    exact Function.extend_apply' _ _ _ h
  | i+3 =>
    have e := graft_apply lift_inj (bank p) (bank q k) (i+2)
    cases i <;> exact e

theorem Step.lift {p : Cmd} {x y : Deck} {t : ℕ} (h : Step p x y t)
    (f : Deck) (k : Word) :
    Runs (p.rename liftPort) (bank (join x f) k) t (bank (join y f) k) := by
  simpa only [bank_graft] using (h f).rename lift_inj (bank (join x f) k)
/-- A command returns a single tag. True schedules a child and its continuation.
False returns directly to the next outstanding continuation. -/
def schedule : Cmd :=
  branch 0 skip (pop 0) (pop 0 ;; push 2 true ;; push 2 false)

def tick (enter resume : Cmd) : Cmd :=
  branch 2 skip (pop 2 ;; enter.rename liftPort) (pop 2 ;; resume.rename liftPort) ;;
    schedule

def drive (enter resume : Cmd) := push 2 false ;; loop 2 (tick enter resume)

def pending (b : Bool) (k : Word) : Word := if b then false :: true :: k else k

theorem schedule_runs (p : Deck) (b : Bool) (k : Word) :
    Runs schedule (bank (tag b p) k) 4 (bank p (pending b k)) := by
  have a := Runs.pop (σ := bank (tag b p) k) (r := 0)
  simp [tag] at a
  apply Runs.branch (T := 3)
  cases b with
  | false => exact a.mono (by decide)
  | true =>
    have c := a.seq ((Runs.push (r := 2) (a := true)).seq (Runs.push (r := 2) (a := false)))
    simpa [select, tag, pending] using c

theorem tick_runs {enter resume : Cmd} {x y : Deck} {t : ℕ} {b d : Bool}
    (h : Step (if b then resume else enter) x (tag d y) t) (f : Deck) (k : Word) :
    Runs (tick enter resume) (bank (join x f) (b::k)) (t+6)
      (bank (join y f) (pending d k)) := by
  have a := Runs.pop (r := 2) (σ := bank (join x f) (b::k))
  simp at a
  have z : Runs (branch 2 skip (pop 2 ;; enter.rename liftPort)
      (pop 2 ;; resume.rename liftPort)) (bank (join x f) (b::k)) (1+t+1)
      (bank (tag d (join y f)) k) := by
    apply Runs.branch
    cases b <;> exact a.seq (h.lift f k)
  exact (z.seq (schedule_runs _ d k)).mono (by omega)

/-- Cost of one pending task up to, but excluding, the rest of the stack. -/
def Task (enter resume : Cmd) (b : Bool) (x y : Deck) (t : ℕ) : Prop :=
  ∀ f k ρ u, Runs (loop 2 (tick enter resume)) (bank (join y f) k) u ρ →
    Runs (loop 2 (tick enter resume)) (bank (join x f) (b :: k)) (t+u) ρ

namespace Task
variable {enter resume : Cmd} {x y z p q : Deck} {b : Bool} {t u v : ℕ}

theorem mono (h : Task enter resume b x y t) (le : t ≤ u) :
    Task enter resume b x y u := fun f k ρ n a => (h f k ρ n a).mono (by omega)

theorem frame (h : Task enter resume b x y t) (a : Deck) :
    Task enter resume b (join x a) (join y a) t := by
  intro f k ρ n g
  rw [join_assoc] at g ⊢
  exact h _ k ρ n g

theorem done (h : Step (if b then resume else enter) x (tag false y) t) :
    Task enter resume b x y (t+7) := by
  intro f k ρ n g
  exact (Runs.again (by simp) (tick_runs h f k) g).mono (by omega)

theorem spawn (h : Step (if b then resume else enter) x (tag true p) t)
    (child : Task enter resume false p q u) (rest : Task enter resume true q y v) :
    Task enter resume b x y (t+7+u+v) := by
  intro f k ρ n g
  have a := child f (true :: k) ρ _ (rest f k ρ n g)
  exact (Runs.again (by simp) (tick_runs h f k) a).mono (by omega)

theorem run (h : Task enter resume false x y t) :
    Step (drive enter resume) x y (t+2) := by
  intro f
  have a := Runs.push (σ := bank (join x f)) (r := 2) (a := false)
  simp at a
  exact (a.seq (h f [] _ 1 (Runs.done rfl))).mono (by omega)

end Task

/-- Inspect and consume one tag. -/
def choose (z o : Cmd) : Cmd := branch 0 skip (pop 0 ;; z) (pop 0 ;; o)

theorem choose_step {z o : Cmd} {x y : Deck} {t : ℕ} (b : Bool)
    (h : Step (if b then o else z) x y t) :
    Step (choose z o) (tag b x) y (t+2) := by
  intro f
  have a := (Step.pop x b).seq h f
  apply Runs.branch (T := t+1)
  cases b <;> exact a.mono (by omega)

theorem bank_swap (p : Deck) :
    bank p ∘ (Equiv.swap 0 1).symm = bank p.swap := by
  funext i
  match i with
  | 0 | 1 => simp
  | i+2 =>
    simp [Equiv.swap_apply_of_ne_of_ne (by omega : i+2 ≠ 0) (by omega : i+2 ≠ 1)]
    cases i <;> rfl

def flip (p : Cmd) : Cmd := p.rename (Equiv.swap 0 1)

theorem Step.flip {p : Cmd} {x y : Deck} {t : ℕ} (h : Step p x y t) :
    Step (Stack.flip p) x.swap y.swap t := by
  intro f
  have a := relabel (Equiv.swap 0 1) (h f.swap)
  rw [bank_swap, bank_swap] at a
  exact a

/-- A simple caller used for tail iteration. The body consumes one state, and
returns a bit indicating whether another iteration is required. -/
def iterate (body : Cmd) := drive body (.push 0 false)

theorem tail_done {c : Cmd} {x y : Deck} {t : ℕ} (h : Step c x (tag false y) t) :
    Task c (.push 0 false) false x y (t+7) := Task.done h

theorem tail_next {c : Cmd} {x y z : Deck} {t u : ℕ}
    (h : Step c x (tag true y) t) (a : Task c (.push 0 false) false y z u) :
    Task c (.push 0 false) false x z (t+7+u+8) :=
  Task.spawn h a (Task.done (Step.push z false))

end EntropyFiber.Multiply.Stack
