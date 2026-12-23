module

public import EntropyFiber.Multiply.Engine

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def countBody := choose (push 0 false) (pop 0 ;; push 1 false ;; push 1 true ;; push 0 true)
def countWord := iterate countBody

theorem countWord_task (x : Word) (a : ℕ) :
    Task countBody (push 0 false) false (wrap x,unary a) ([],unary (x.length+a))
      (21*x.length+10) := by
  induction x generalizing a with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact tail_done (choose_step (x := ([],unary a)) false (Step.push _ false))
  | cons b x ih =>
    have p := (Step.pop (wrap x,unary a) b).seq
      ((Step.rightPush _ _ false).seq ((Step.rightPush _ _ true).seq (Step.push _ true)))
    have h : Step countBody (wrap (b::x),unary a) (tag true (wrap x,unary (a+1))) 6 := by
      rw [unary_succ]
      exact choose_step (x := (b::wrap x,unary a)) true p
    rw [List.length_cons, show x.length+1+a = x.length+(a+1) by omega]
    exact (tail_next h (ih (a+1))).mono (by omega)

theorem countWord_step (x : Word) (a : ℕ) :
    Step countWord (wrap x,unary a) ([],unary (x.length+a)) (21*x.length+12) :=
  (countWord_task x a).run

def capacity := (dupWord ;; flip dupWord) ;; push 1 false ;; countWord ;; flip sendWord ;;
  flip countWord ;; putSize ;; putSize ;; push 0 false

/-- Count both payloads and the two signs. The counter is built from the inputs,
including at the outermost call where no size information is supplied. -/
theorem capacity_step (x y : Word) :
    Step capacity (wrap x,wrap y) (mulArg (x.length+y.length+2) x y)
      (200*(x.length+y.length+2)) := by
  have a := (dupWord_step x).both (dupWord_step y)
  have b := (countWord_step x 0).extend (wrap x) (wrap y ++ wrap y)
  rw [List.nil_append, Nat.add_zero] at b
  have c := passR_step (ticks x.length) (wrap y ++ wrap y) (wrap x)
  rw [ticks_length] at c
  have d := (countWord_step y x.length).flip.frame (wrap x, wrap y)
  simp only [join,Prod.swap,List.nil_append,Nat.add_comm y.length x.length] at d
  have e := (putSize_step (x.length+y.length) (wrap x) (wrap y)).seq
    ((putSize_step (x.length+y.length+1) _ _).seq (Step.push _ false))
  exact (a.seq ((Step.rightPush _ _ false).seq (b.seq (c.seq (d.seq e))))).mono (by omega)

def unsignedCmd := capacity ;; engine

theorem unsignedCmd_step (x y : Word) :
    Step unsignedCmd (wrap x,wrap y) (number (value x*value y),[])
      (65000300*treeCost (x.length+y.length+2)) := by
  have f := engine_step (x.length+y.length+2) (by omega) x y (by omega) (by omega)
  exact ((capacity_step x y).seq f).mono
    (by have := treeCost_ge (x.length+y.length+2); omega)

end EntropyFiber.Multiply.Stack
