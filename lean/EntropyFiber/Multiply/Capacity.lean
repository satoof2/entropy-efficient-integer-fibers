module

public import EntropyFiber.Multiply.Batch

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

/-- Halve a unary counter, rounding down. -/
def halfOne := pop 0 ;; choose (push 0 false)
  (pop 0 ;; push 1 false ;; push 1 true ;; push 0 true)
def halfBody := choose (push 0 false) halfOne

theorem halfTwo_step (n a : ℕ) :
    Step halfBody (unary (n+2),unary a) (tag true (unary n,unary (a+1))) 9 := by
  have p := (Step.pop (unary n,unary a) false).seq
    ((Step.rightPush _ _ false).seq ((Step.rightPush _ _ true).seq (Step.push _ true)))
  have q := choose_step (z := push 0 false)
    (o := pop 0 ;; push 1 false ;; push 1 true ;; push 0 true) true p
  rw [unary_succ,unary_succ,unary_succ]
  exact choose_step (z := push 0 false) (o := halfOne) true ((Step.pop _ false).seq q)

theorem half_task (n a : ℕ) :
    Task halfBody (push 0 false) false (unary n,unary a)
      ([],unary (a + n/2)) (12*n+12) := by
  match n with
  | 0 =>
    have h := choose_step (z := push 0 false) (o := halfOne) false (Step.push ([],unary a) false)
    exact (tail_done h).mono (by omega)
  | 1 =>
    have q := choose_step (z := push 0 false)
      (o := pop 0 ;; push 1 false ;; push 1 true ;; push 0 true) false
      (Step.push ([],unary a) false)
    have h := choose_step (z := push 0 false) (o := halfOne) true ((Step.pop _ false).seq q)
    exact (tail_done h).mono (by omega)
  | n+2 =>
    rw [show a + (n+2)/2 = a+1+n/2 by omega]
    exact (tail_next (halfTwo_step n a) (half_task n (a+1))).mono (by omega)

def halve := push 1 false ;; iterate halfBody ;; flip sendWord

theorem halve_step (n : ℕ) :
    Step halve (unary n,[]) (unary (n/2),[]) (41*n+45) := by
  have p := (half_task n 0).run
  rw [Nat.zero_add] at p
  have q := (sendWord_step (ticks (n/2))).flip
  rw [ticks_length] at q
  exact ((Step.rightPush _ [] false).seq (p.seq q)).mono (by omega)

def halves : ℕ → Cmd
  | 0 => skip
  | k+1 => halve ;; halves k

theorem halves_step (k n : ℕ) :
    Step (halves k) (unary n,[]) (unary (n/2^k),[]) (45*k*(n+1)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,Nat.div_one]
    exact (Step.skip _).mono (Nat.zero_le _)
  | succ k ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    apply ((halve_step n).seq (ih (n/2))).mono
    nlinarith [Nat.mul_le_mul_left k (show n/2 ≤ n by omega)]

def beginPlan := putOne ;; putSize ;; putSize ;; putOne ;; push 0 false
def recursePlan := push 0 true ;; halves 2 ;; push 0 true
def buildEnter := choose beginPlan recursePlan
def buildResume := doubleUnary ;; under readWord putSize ;; push 0 false
def buildPlan := drive buildEnter buildResume

theorem beginPlan_step :
    Step buildEnter (unary 0,[]) (tag false (plan 0,[])) 13 := by
  have p := (putOne_step [] []).seq ((putSize_step 1 [] []).seq
    ((putSize_step 2 [] []).seq ((putOne_step _ _).seq (Step.push _ false))))
  exact choose_step (z := beginPlan) (o := recursePlan) false p

theorem recursePlan_step (n : ℕ) (hn : 0 < n) :
    Step buildEnter (unary n,[]) (tag true (unary (n/4),[])) (90*(n+1)+4) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := halves_step 2 (n+1)
    rw [unary_succ] at h ⊢
    have a := (Step.push (false::unary n,[]) true).seq (h.seq (Step.push _ true))
    exact (choose_step (z := beginPlan) (o := recursePlan) true a).mono (by omega)

theorem buildResume_step (t : ℕ) :
    Step buildResume (plan t,[]) (tag false (plan (t+1),[])) (280*2^t+119) := by
  have a := (doubleUnary_step (2^t)).left (unary (t+2+1))
  have b := (putSize_step (t+2+1) [] []).bury (ticks (2^t+2^t))
  simp only [List.append_nil,ticks_length] at b
  unfold plan spec
  rw [pow_succ, Nat.mul_two]
  exact (a.seq (b.seq (Step.push _ false))).mono (by omega)

theorem level_width (n : ℕ) : 2^blockLevel n ≤ 2*(n+1) := by
  have h := blockLevel_capacity n
  nlinarith

theorem buildPlan_task (n : ℕ) :
    Task buildEnter buildResume false (unary n,[]) (plan (blockLevel n),[]) (1200*n+20) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact Task.done beginPlan_step
    have c := ih (n/4) (by omega)
    have r := Task.done (enter := buildEnter) (resume := buildResume) (b := true)
      (buildResume_step (blockLevel (n/4)))
    rw [level_quarter n (by omega)]
    exact (Task.spawn (b := false) (recursePlan_step n (by omega)) c r).mono
      (by have := level_width (n/4); omega)

theorem buildPlan_step (n : ℕ) :
    Step buildPlan (unary n,[]) (plan (blockLevel n),[]) (1200*n+22) :=
  (buildPlan_task n).run

/-- The branch test and the analytical recurrence have the same threshold. -/
def smallPrep := eraseWord ;; push 0 false
def bigPrep := pop 0 ;; eraseWord ;; buildPlan ;; push 0 true
def prep := (dupWord ;; halves 15) ;; choose smallPrep bigPrep

theorem prepPrefix_step (n : ℕ) :
    Step (dupWord ;; halves 15) (unary n,[]) (unary (n/2^15) ++ unary n,[])
      (800*(n+1)) := by
  have p := dupWord_step (ticks n)
  rw [ticks_length] at p
  exact (p.seq ((halves_step 15 n).left (unary n))).mono (by omega)

theorem prep_small (n : ℕ) (h : n.size < 16) :
    Step prep (unary n,[]) (tag false ([],[])) (2100*(n+1)) := by
  have a := prepPrefix_step n
  rw [Nat.div_eq_of_lt (Nat.size_le.mp (show n.size ≤ 15 by omega))] at a
  have f := eraseWord_step (ticks n)
  rw [ticks_length] at f
  have b := choose_step (z := smallPrep) (o := bigPrep) false (f.seq (Step.push _ false))
  exact (a.seq b).mono (by omega)

theorem prep_big (n : ℕ) (h : 16 ≤ n.size) :
    Step prep (unary n,[]) (tag true (plan (blockLevel n),[])) (2100*(n+1)) := by
  have hp : 0 < n/2^15 := Nat.div_pos (Nat.lt_size.mp h) (by decide)
  obtain ⟨q,hq⟩ : ∃ q, n/2^15 = q+1 := ⟨n/2^15-1,by omega⟩
  have a := prepPrefix_step n
  rw [hq, unary_succ] at a
  have f := (eraseWord_step (ticks q)).left (unary n)
  rw [ticks_length,List.nil_append] at f
  have b := choose_step (z := smallPrep) (o := bigPrep) true
    ((Step.pop _ false).seq (f.seq ((buildPlan_step n).seq (Step.push _ true))))
  exact (a.seq b).mono (by omega)

end EntropyFiber.Multiply.Stack
