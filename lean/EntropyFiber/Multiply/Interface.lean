module

public import EntropyFiber.Multiply.Normalize

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

/-- Transfer a stack in its original order through one empty auxiliary stack. -/
def move (a b t : ℕ) := drain a t ;; drain t b

theorem move_runs {a b t : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (σ : Store) (ht : σ t = []) :
    Runs (move a b t) σ (8*(σ a).length+2)
      (Function.update (Function.update σ a []) b (σ a ++ σ b)) := by
  have p := drain_runs hat σ
  rw [ht, List.append_nil] at p
  have q := drain_runs hbt.symm (Function.update (Function.update σ a []) t (σ a).reverse)
  simp only [Function.update_self, Function.update_of_ne hbt, Function.update_of_ne hab.symm,
    List.reverse_reverse, List.length_reverse, Function.update_idem] at q
  refine (p.seq q).mono (by omega) |>.congr ?_
  have e : Function.update (Function.update σ a []) t [] = Function.update σ a [] := by
    funext i
    by_cases h : i = t
    · subst i; simp [hat.symm,ht]
    · simp [h]
  rw [e]

def wrapBit (b : Bool) := pop 2 ;; push 0 b ;; push 0 true
def wrapLoop := loop 2 (branch 2 skip (wrapBit false) (wrapBit true))

theorem wrapLoop_runs (x y k : Word) :
    Runs wrapLoop (bank (wrap x,y) k) (5*k.length+1) (bank (wrap (k.reverse ++ x),y)) := by
  induction k generalizing x with
  | nil =>
    simpa [wrapLoop] using (Runs.done (σ := bank (wrap x,y)) (r := 2)
      (c := branch 2 skip (wrapBit false) (wrapBit true)) rfl)
  | cons b k ih =>
    have a : Runs (branch 2 skip (wrapBit false) (wrapBit true))
        (bank (wrap x,y) (b::k)) 4 (bank (wrap (b::x),y) k) := by
      apply Runs.branch (T := 3)
      have r := (Runs.pop (r := 2) (σ := bank (wrap x,y) (b::k))).seq
        ((Runs.push (r := 0) (a := b)).seq (Runs.push (r := 0) (a := true)))
      cases b <;> simpa [select, wrapBit,wrap] using r
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply (Runs.again (by simp) a (ih (b::x))).mono
    simp only [List.length_cons]; omega

def wrapInput := drain 0 2 ;; push 0 false ;; wrapLoop

theorem wrapInput_runs (x y : Word) :
    Runs wrapInput (bank (x,y)) (9*x.length+3) (bank (wrap x,y)) := by
  have a := drain_runs (a := 0) (b := 2) (by decide) (bank (x,y))
  have b := Runs.push (r := 0) (a := false) (σ := bank ([],y) x.reverse)
  have c := wrapLoop_runs [] y x.reverse
  simp at a b c
  exact (a.seq (b.seq c)).mono (by omega)

def wrapSigned := choose (wrapInput ;; push 0 false) (wrapInput ;; push 0 true)

theorem wrapSigned_runs (z : ℤ) (y : Word) :
    Runs wrapSigned (bank (intBits z,y)) (9*(intBits z).length+6) (bank (signed z,y)) := by
  have a := Runs.pop (r := 0) (σ := bank (intBits z,y))
  simp only [bank_zero, put_zero, intBits, List.tail_cons] at a
  have h := a.seq ((wrapInput_runs (natBits z.natAbs) y).seq
    (Runs.push (r := 0) (a := decide (z < 0))))
  simp at h
  apply Runs.branch (T := 9*(intBits z).length+5)
  unfold signed intBits
  cases e : decide (z < 0) <;> rw [e] at h <;> apply h.mono <;> simp <;> omega

def unwrapBit (b : Bool) := push 1 b ;; push 0 true
def unwrapBody := choose (push 0 false) (choose (unwrapBit false) (unwrapBit true))

theorem unwrap_task (x y : Word) :
    Task unwrapBody (push 0 false) false (wrap x,y) ([],x.reverse ++ y) (21*x.length+10) := by
  induction x generalizing y with
  | nil =>
    have h : Step unwrapBody (wrap [],y) (tag false ([],y)) 3 :=
      choose_step (x := ([],y)) false (Step.push _ false)
    exact tail_done h
  | cons b x ih =>
    have bit : Step (if b then unwrapBit true else unwrapBit false)
        (wrap x,y) (tag true (wrap x,b::y)) 2 := by
      cases b <;> exact (Step.rightPush _ _ _).seq (Step.push _ true)
    have body : Step unwrapBody (wrap (b::x),y)
        (tag true (wrap x,b::y)) 6 :=
      choose_step (x := (b :: wrap x,y)) true (choose_step (x := (wrap x,y)) b bit)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply (tail_next body (ih (b::y))).mono
    simp only [List.length_cons]; omega

def unwrapOutput := iterate unwrapBody ;; drain 1 0

theorem unwrapOutput_runs (x : Word) :
    Runs unwrapOutput (bank (wrap x,[])) (25*x.length+13) (bank (x,[])) := by
  have a := (unwrap_task x []).run.closed
  rw [List.append_nil] at a
  have b := drain_runs (a := 1) (b := 0) (by decide) (bank ([],x.reverse))
  simp at b
  exact (a.seq b).mono (by omega)

def unwrapSigned := choose (unwrapOutput ;; push 0 false) (unwrapOutput ;; push 0 true)

theorem unwrapSigned_runs (z : ℤ) :
    Runs unwrapSigned (bank (signed z,[])) (25*(intBits z).length+16) (bank (intBits z,[])) := by
  have a := Runs.pop (r := 0) (σ := bank (signed z,[]))
  simp only [bank_zero, put_zero, signed, List.tail_cons] at a
  have h := a.seq ((unwrapOutput_runs (natBits z.natAbs)).seq
    (Runs.push (r := 0) (a := decide (z < 0))))
  simp at h
  apply Runs.branch (T := 25*(intBits z).length+15)
  unfold signed intBits
  cases e : decide (z < 0) <;> rw [e] at h <;> apply h.mono <;> simp <;> omega


def input (p : ℤ × ℤ) : Store := fun r =>
  if r = 1 then intBits p.1 else if r = 2 then intBits p.2 else []

def width (p : ℤ × ℤ) := (intBits p.1).length + (intBits p.2).length

theorem input_eq (x y : ℤ) : input (x,y) = bank ([],intBits x) (intBits y) := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

def loadPair := move 1 0 3 ;; move 2 1 3 ;; wrapSigned ;; flip wrapSigned

theorem loadPair_runs (x y : ℤ) :
    Runs loadPair (input (x,y)) (17*width (x,y)+16) (bank (signed x,signed y)) := by
  rw [input_eq]
  have a := move_runs (a := 1) (b := 0) (t := 3) (by decide) (by decide) (by decide)
    (bank ([],intBits x) (intBits y)) rfl
  have b := move_runs (a := 2) (b := 1) (t := 3) (by decide) (by decide) (by decide)
    (bank (intBits x,[]) (intBits y)) rfl
  have d := relabel (Equiv.swap 0 1) (wrapSigned_runs y (signed x))
  rw [bank_swap, bank_swap] at d
  simp at a b
  apply (a.seq (b.seq ((wrapSigned_runs x (intBits y)).seq d))).mono
  simp only [width]
  omega

def arithCmd (sub : Bool) := loadPair ;; signedArith sub ;; unwrapSigned
def lessCmd := loadPair ;; signedLess

theorem result_width (s : Bool) (x y : ℤ) :
    (intBits (if s then x-y else x+y)).length ≤ width (x,y) := by
  let n := max x.natAbs.size y.natAbs.size
  have h : (if s then x-y else x+y).natAbs.size ≤ n+1 := by
    rw [Nat.size_le, pow_succ]
    have hx := Nat.size_le.mp (le_max_left x.natAbs.size y.natAbs.size)
    have hy := Nat.size_le.mp (le_max_right x.natAbs.size y.natAbs.size)
    unfold n; split <;> omega
  simp only [width, length_intBits]
  unfold n at h
  omega

theorem arithCmd_runs (sub : Bool) (x y : ℤ) :
    Runs (arithCmd sub) (input (x,y)) (226*(width (x,y)+1))
      (bank (intBits (if sub then x-y else x+y),[])) := by
  apply ((loadPair_runs x y).seq
    ((signedArith_step sub x y).closed.seq (unwrapSigned_runs _))).mono
  have h := result_width sub x y
  simp only [width, intBits, List.length_cons] at h ⊢
  omega

theorem lessCmd_runs (x y : ℤ) :
    Runs lessCmd (input (x,y)) (267*(width (x,y)+1)) (bank ([decide (x < y)],[])) := by
  apply ((loadPair_runs x y).seq (signedLess_step x y).closed).mono
  simp only [width, intBits, List.length_cons]
  omega

theorem linear_affordable {ι : Type*} {p : Cmd} {L : ι → ℕ} {a b : ι → Store}
    (C : ℕ) (hc : 0 < C) (h : ∀ i, Runs p (a i) (C*(L i+1)) (b i)) :
    Affordable p L (fun _ => 1) a b := by
  refine ⟨0, Budget.unit.scale C (by positivity), fun i => ⟨_, ?_, h i⟩⟩
  simp [Budget.soft_scale]

theorem arithCmd_affordable (sub : Bool) :
    Affordable (arithCmd sub) width (fun _ => 1) input
      (fun p => bank (intBits (if sub then p.1-p.2 else p.1+p.2),[])) :=
  linear_affordable 226 (by decide) fun p => arithCmd_runs sub p.1 p.2

theorem lessCmd_affordable :
    Affordable lessCmd width (fun _ => 1) input
      (fun p => bank ([decide (p.1 < p.2)],[])) :=
  linear_affordable 267 (by decide) fun p => lessCmd_runs p.1 p.2

end EntropyFiber.Multiply.Stack
