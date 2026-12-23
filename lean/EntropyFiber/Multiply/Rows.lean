module

public import EntropyFiber.Multiply.Residue

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

/-- Delimited lists of delimited, least-significant-first words. -/
def rows : List Word → Word := series wrap
def mass (l : List Word) := (rows l).length

@[simp] theorem rows_nil : rows [] = [false] := rfl
theorem rows_cons (x : Word) (xs : List Word) : rows (x::xs) = true :: (wrap x ++ rows xs) := rfl

@[simp] theorem mass_nil : mass [] = 1 := rfl
theorem mass_cons (x : Word) (xs : List Word) :
    mass (x::xs) = 2*x.length+2+mass xs := by
  simp [mass, rows_cons, Code.length_wrap]
  omega

theorem mass_append (xs ys : List Word) :
    mass (xs ++ ys) + 1 = mass xs + mass ys := by
  induction xs with
  | nil => simp; omega
  | cons x xs ih => simp only [List.cons_append, mass_cons]; omega

theorem mass_reverse (xs : List Word) : mass xs.reverse = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := mass_append xs.reverse [x]
    rw [List.reverse_cons, mass_cons]
    rw [mass_cons, mass_nil] at h
    omega

theorem mass_le (xs : List Word) (m : ℕ) (h : ∀ x ∈ xs, x.length ≤ m) :
    mass xs ≤ (2*m+2)*xs.length+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun a ha => h a (by simp [ha]))
    have := h x (by simp)
    rw [mass_cons, List.length_cons, Nat.mul_succ]
    omega

def readRows := scan readWord
def sendRows := send readRows
def dupRows := fork readRows ;; flip sendRows

theorem readRows_step (xs : List Word) : Read readRows (rows xs) (47*mass xs) :=
  scan_read (enc := wrap) 25 read_word xs

theorem sendRows_step (xs : List Word) :
    Step sendRows (rows xs,[]) ([],rows xs) (51*mass xs+1) := by
  apply (readRows_step xs).send_step.mono
  unfold mass; omega

theorem dupRows_step (xs : List Word) :
    Step dupRows (rows xs,[]) (rows xs ++ rows xs,[]) (103*mass xs+2) := by
  have a := (sendRows_step xs).flip.frame (rows xs,[])
  simp only [join, List.append_nil] at a
  apply ((readRows_step xs).fork_step.seq a).mono
  unfold mass; omega

theorem Step.buryRows {p : Cmd} {a b x y : Word} {t : ℕ}
    (h : Step p (a,b) (x,y) t) (l : List Word) :
    Step (under readRows p) (rows l ++ a,b) (rows l ++ x,y) (t+51*mass l+1) := by
  apply ((readRows_step l).under_step h).mono
  unfold mass; omega

def reverseRowsBody := choose (push 0 false) (sendWord ;; push 1 true ;; push 0 true)
def reverseRows := iterate reverseRowsBody

theorem reverseRows_task (x y : List Word) :
    Task reverseRowsBody (push 0 false) false (rows x, rows y)
      ([],rows (x.reverse ++ y)) (29*mass x) := by
  induction x generalizing y with
  | nil =>
    have a : Step reverseRowsBody (rows [],rows y) (tag false ([],rows y)) 3 :=
      choose_step (x := ([],rows y)) false (Step.push _ false)
    exact (tail_done a).mono (by decide)
  | cons b xs ih =>
    have p := (pass_step b (rows xs) (rows y)).seq
      ((Step.rightPush _ _ true).seq (Step.push _ true))
    have h : Step reverseRowsBody (rows (b::xs),rows y)
        (tag true (rows xs,rows (b::y))) (58*b.length+30+(1+1)+2) :=
      choose_step (x := (wrap b ++ rows xs,rows y)) true p
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply (tail_next h (ih (b::y))).mono
    rw [mass_cons]
    omega

theorem reverseRows_step (x y : List Word) :
    Step reverseRows (rows x,rows y) ([],rows (x.reverse ++ y)) (29*mass x+2) :=
  (reverseRows_task x y).run

def appendRows := (push 1 false ;; reverseRows) ;; flip reverseRows

theorem appendRows_step (x y : List Word) :
    Step appendRows (rows x ++ rows y,[]) (rows (x++y),[]) (58*mass x+5) := by
  have a := ((Step.rightPush (rows x) [] false).seq (reverseRows_step x [])).left (rows y)
  simp only [List.nil_append, List.append_nil] at a
  have b := (reverseRows_step x.reverse y).flip
  rw [List.reverse_reverse, mass_reverse] at b
  exact (a.seq b).mono (by omega)

def recordRead := readBitCmd ;; readWord
theorem recordRead_step (x : Word) :
    Read recordRead (true :: wrap x) (3+25*(wrap x).length) := (read_bit true).seq (read_word x)

def recordBits : List Word → Word
  | [] => []
  | x::xs => true :: (wrap x ++ recordBits xs)

theorem recordBits_end (xs : List Word) : recordBits xs ++ [false] = rows xs := by
  induction xs <;> simp [*, recordBits, rows_cons, List.append_assoc]

theorem recordBits_length (xs : List Word) : (recordBits xs).length + 1 = mass xs := by
  rw [mass, ← recordBits_end, List.length_append]; rfl

def Emits (p r : Cmd) (x y : Deck) (w : Word) (T : ℕ) : Prop :=
  ∃ t ≤ T, Stream p r x y w t

namespace Emits
variable {p r : Cmd} {x y z : Deck} {v w : Word} {t u a b : ℕ}

theorem mono (h : Emits p r x y w t) (le : t ≤ u) : Emits p r x y w u := by
  obtain ⟨n,hn,g⟩ := h
  exact ⟨n,hn.trans le,g⟩

theorem stop (h : Step p x (tag false y) t) : Emits p r x y [] (t+5) :=
  ⟨_,le_rfl,.stop h⟩

theorem more (h : Step p x (tag true (v ++ y.1,y.2)) a) (g : Read r v b)
    (rest : Emits p r y z w t) : Emits p r x z (v++w) (a+b+3+t) := by
  obtain ⟨n,hn,q⟩ := rest
  exact ⟨_,Nat.add_le_add_left hn _,.more h g q⟩

theorem run (h : Emits p r x y w t) :
    Step (emit p r) x (w ++ y.1, y.2) (t+4*w.length+2) := by
  obtain ⟨n,hn,g⟩ := h
  exact g.run.mono (by omega)

end Emits

def weave {α : Type*} : List α → List α → List α
  | x :: xs, y :: ys => x :: y :: weave xs ys
  | _, _ => []

def splitBody := choose (push 0 false ;; push 0 false)
  (under readWord (pop 0 ;; sendWord ;; push 1 true) ;; push 0 true ;; push 0 true)

theorem split_more (a b : Word) (xs ys : List Word) :
    Step splitBody (rows (a::b::xs),rows ys)
      (tag true ((true :: wrap a) ++ rows xs,rows (b::ys)))
      (58*a.length+58*b.length+66) := by
  have p := ((Step.pop (wrap b ++ rows xs,rows ys) true).seq
    ((pass_step b (rows xs) (rows ys)).seq (Step.rightPush _ _ true))).bury a
  have q := p.seq ((Step.push _ true).seq (Step.push _ true))
  have z : Step splitBody (rows (a::b::xs),rows ys)
      (tag true ((true :: wrap a) ++ rows xs,rows (b::ys)))
      ((1+(58*b.length+30+1)+58*a.length+30)+(1+1)+2) :=
    choose_step (x := (wrap a ++ rows (b::xs), rows ys)) true q
  exact z.mono (by omega)

theorem split_trace (u v acc : List Word) (h : u.length = v.length) :
    Emits splitBody recordRead (rows (weave u v),rows acc)
      ([false],rows (v.reverse ++ acc)) (recordBits u) (55*(mass u+mass v)) := by
  induction u generalizing v acc with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    have z : Step splitBody (rows [],rows acc) (tag false ([false],rows acc)) 4 :=
      choose_step (x := ([],rows acc)) false ((Step.push _ false).seq (Step.push _ false))
    exact (Emits.stop (r := recordRead) z).mono (by decide)
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have z := Emits.more (split_more a b (weave u v) acc) (recordRead_step a)
        (ih v (b::acc) (by simpa using h))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      have he : (true :: wrap a) ++ recordBits u = recordBits (a::u) := rfl
      rw [he] at z
      apply z.mono
      rw [mass_cons, mass_cons, Code.length_wrap]
      omega

/-- Place the odd-indexed column first, followed by the even-indexed one. -/
def splitRows := push 1 false ;; emit splitBody recordRead ;; push 0 false ;; flip reverseRows

theorem splitRows_step (u v : List Word) (h : u.length = v.length) :
    Step splitRows (rows (weave u v),[]) (rows v ++ rows u,[]) (84*(mass u+mass v)+5) := by
  have p := (split_trace u v [] h).run
  simp only [List.append_nil, recordBits_end] at p
  have z := (reverseRows_step v.reverse []).flip.frame (rows u,[])
  simp only [join, List.append_nil, List.reverse_reverse, mass_reverse] at z
  apply ((Step.rightPush _ [] false).seq (p.seq ((Step.push _ false).seq z))).mono
  have := recordBits_length u
  omega

end EntropyFiber.Multiply.Stack
