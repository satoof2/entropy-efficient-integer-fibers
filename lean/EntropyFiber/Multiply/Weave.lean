module

public import EntropyFiber.Multiply.Digits

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def weaveBody := choose (pop 1 ;; push 0 false ;; push 0 false)
  (pop 1 ;; push 0 true ;; flip sendWord ;; push 0 true ;; push 0 true)
def weaveRead := recordRead ;; recordRead
def weaveCmd := emit weaveBody weaveRead

theorem weave_more (a b : Word) (xs ys : List Word) :
    Step weaveBody (rows (b::ys),rows (a::xs))
      (tag true (((true :: wrap a) ++ (true :: wrap b)) ++ rows ys,rows xs))
      (58*a.length+36) := by
  have f := passR_step a (rows xs) (rows (b::ys))
  have h := (Step.rightPop (wrap b ++ rows ys) (wrap a ++ rows xs) true).seq
    ((Step.push _ true).seq (f.seq ((Step.push _ true).seq (Step.push _ true))))
  rw [List.append_assoc]
  exact (choose_step (z := pop 1 ;; push 0 false ;; push 0 false)
    (o := pop 1 ;; push 0 true ;; flip sendWord ;; push 0 true ;; push 0 true)
    true h).mono (by omega)

theorem weave_trace (u v : List Word) (h : u.length = v.length) :
    Emits weaveBody weaveRead (rows v,rows u)
      ([false],[]) (recordBits (weave u v)) (55*(mass u+mass v)) := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    have z : Step weaveBody (rows [],rows []) (tag false ([false],[])) 5 :=
      choose_step (x := ([],[false])) false ((Step.rightPop _ _ false).seq
        ((Step.push _ false).seq (Step.push _ false)))
    exact (Emits.stop (r := weaveRead) z).mono (by decide)
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have z := Emits.more (weave_more a b u v)
        ((recordRead_step a).seq (recordRead_step b)) (ih v (by simpa using h))
      rw [List.append_assoc] at z
      change Emits _ _ _ _ ((true :: wrap a) ++ ((true :: wrap b) ++ recordBits (weave u v))) _
      apply z.mono
      rw [mass_cons, mass_cons, Code.length_wrap, Code.length_wrap]
      omega

theorem mass_weave (u v : List Word) : mass (weave u v) ≤ mass u+mass v := by
  induction u generalizing v with
  | nil => simp [weave]
  | cons a u ih =>
    cases v with
    | nil => simp [weave]
    | cons b v =>
      rw [weave,mass_cons,mass_cons,mass_cons,mass_cons]
      have := ih v
      omega

theorem weaveCmd_step (u v : List Word) (h : u.length = v.length) :
    Step weaveCmd (rows v,rows u) (rows (weave u v),[]) (59*(mass u+mass v)) := by
  have a := (weave_trace u v h).run
  rw [recordBits_end] at a
  have := mass_weave u v
  have := recordBits_length (weave u v)
  exact a.mono (by omega)

def reunite := sendRows ;; weaveCmd

theorem reunite_step (u v : List Word) (h : u.length = v.length) :
    Step reunite (rows u ++ rows v,[]) (rows (weave u v),[]) (110*(mass u+mass v)+1) := by
  have a := (sendRows_step u).left (rows v)
  rw [List.nil_append] at a
  exact (a.seq (weaveCmd_step _ _ h)).mono (by omega)

end EntropyFiber.Multiply.Stack
