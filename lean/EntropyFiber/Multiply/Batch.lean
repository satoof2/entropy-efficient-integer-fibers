module

public import EntropyFiber.Multiply.Weave

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

/-- Each action uses its own input, and restores its other tape. -/
theorem Step.both {p q : Cmd} {a b x y : Word} {t u : ℕ}
    (h : Step p (a,[]) (x,[]) t) (g : Step q (b,[]) (y,[]) u) :
    Step (p ;; Stack.flip q) (a,b) (x,y) (t+u) := by
  have f := h.right b
  have k := g.flip.frame (x,[])
  simp only [join, Prod.swap, List.append_nil, List.nil_append] at f k
  exact f.seq k

/-- The scalar and vector functions share one explicit call stack. -/
def mulArg (n : ℕ) (x y : Word) : Deck := (false :: (unary n ++ wrap x),wrap y)
def batchArg (k m : ℕ) (x y : List Word) : Deck :=
  (true :: (spec k m ++ rows x),rows y)

def mark (a b : Bool) := push 0 b ;; push 0 a
def markAfter (r : Cmd) (a b : Bool) := under r (mark a b)

theorem markAfter_step {r : Cmd} {x : Word} {t : ℕ} (h : Read r x t) (a b : Bool) :
    Step (markAfter r a b) (x,[]) (x ++ [a,b],[]) (t+4*x.length+3) := by
  have z := h.under_step ((Step.push ([],[]) b).seq (Step.push _ a))
  rw [List.append_nil] at z
  exact z.mono (by omega)

theorem markRows_step (l : List Word) (a b : Bool) :
    Step (markAfter readRows a b) (rows l,[]) (rows l ++ [a,b],[]) (51*mass l+3) := by
  apply (markAfter_step (readRows_step l) a b).mono
  unfold mass
  omega

def batchLeft := under readTwo splitRows ;; duplicate readTwo ;;
  under readTwo (swapTop readTwo readRows)
def batchRight := splitRows ;; markAfter readRows true false

theorem batchLeft_step (k m : ℕ) (e o : List Word) (h : e.length = o.length) :
    Step batchLeft (spec k m ++ rows (weave e o),[])
      (spec k m ++ (rows o ++ (spec k m ++ rows e)),[])
      (400*(k+m+1)+140*(mass e+mass o)) := by
  have a := (spec_read k m).under_step (splitRows_step e o h)
  have b := (spec_read k m).duplicate_step.left (rows o ++ rows e)
  have c := (spec_read k m).under_step
    ((swap_step (spec_read k m) (readRows_step o)).left (rows e))
  simp only [List.append_assoc,spec_len] at a b c
  apply (a.seq (b.seq c)).mono
  unfold mass
  omega

theorem batchRight_step (e o : List Word) (h : e.length = o.length) :
    Step batchRight (rows (weave e o),[]) (rows o ++ (true::false::rows e),[])
      (135*(mass e+mass o)+8) := by
  have a := (markRows_step o true false).left (rows e)
  rw [List.append_assoc] at a
  exact ((splitRows_step e o h).seq a).mono (by omega)

def batchStart := pop 0 ;; (batchLeft ;; flip batchRight) ;; push 0 true ;; push 0 true

def batchNext := (swapTop readRows (readTwo ;; readRows) ;;
  flip (markAfter readRows true true)) ;; push 0 true ;; push 0 true

theorem batchNext_step (k m : ℕ) (z x y : List Word) :
    Step batchNext (rows z ++ (spec k m ++ rows x),rows y)
      (tag true (join (batchArg k m x y) (rows z,[true,true])))
      (110*(k+m+1)+102*(mass z+mass x+mass y)) := by
  have a := swap_step (readRows_step z) ((spec_read k m).seq (readRows_step x))
  have b := a.both (markRows_step y true true)
  simp only [batchArg,join,List.cons_append,List.append_assoc,spec_len,List.length_append] at b ⊢
  apply (b.seq ((Step.push _ true).seq (Step.push _ true))).mono
  unfold mass
  omega

def putSize := push 0 false ;; push 0 true
theorem putSize_step (k : ℕ) (x y : Word) :
    Step putSize (unary k ++ x,y) (unary (k+1) ++ x,y) 2 := by
  rw [unary_succ]
  exact (Step.push _ false).seq (Step.push _ true)

/-- In a singleton batch the return address also retains the modulus exponent. -/
def leafLeft := under readWord (pop 0) ;; dupWord ;; under readWord exchange ;; putSize
def leafRight := pop 0 ;; markAfter readWord false false

theorem leafLeft_step (m : ℕ) (x : Word) :
    Step leafLeft (unary m ++ rows [x],[])
      (unary (m+1) ++ (wrap x ++ (unary m ++ [false])),[]) (350*m+58*x.length+220) := by
  have a := (Step.pop (wrap x ++ [false],[]) true).bury (ticks m)
  have b := (dupWord_step (ticks m)).left (wrap x ++ [false])
  have c := ((exchange_step (ticks m) x).left [false]).bury (ticks m)
  simp only [List.append_assoc,ticks_length] at a b c
  exact (a.seq (b.seq (c.seq (putSize_step m _ _)))).mono (by omega)

theorem leafRight_step (y : Word) :
    Step leafRight (rows [y],[]) (wrap y ++ [false,false,false],[]) (58*y.length+33) := by
  have a := (markAfter_step (read_word y) false false).left [false]
  rw [List.append_assoc,Code.length_wrap] at a
  exact ((Step.pop _ true).seq a).mono (by omega)

def batchLeaf := (leafLeft ;; flip leafRight) ;; push 0 false ;; push 0 true
def batchBody := choose batchLeaf batchStart
def dispatch (scalar : Cmd) := choose scalar batchBody

def reduceLeaf := under readWord sendWord ;; reduceProduct ;; pop 1 ;; push 0 true ;; push 0 false
def batchFinish := reunite ;; push 0 false
def returnTo (post : Cmd) :=
  chooseR (chooseR reduceLeaf post) (chooseR batchNext batchFinish)


theorem dispatchLeaf (scalar : Cmd) (m : ℕ) (x y : Word) :
    Step (dispatch scalar) (batchArg 0 m [x] [y])
      (tag true (join (mulArg (m+1) x y) (unary m ++ [false],[false,false,false])))
      (350*m+58*(x.length+y.length)+260) := by
  have a := (leafLeft_step m x).both (leafRight_step y)
  have b := choose_step (z := batchLeaf) (o := batchStart)
    false (a.seq ((Step.push _ false).seq (Step.push _ true)))
  simp only [mulArg,join,List.cons_append,List.append_assoc]
  exact (choose_step (z := scalar) (o := batchBody) true b).mono (by omega)

theorem dispatchBatch (scalar : Cmd) (k m : ℕ) (e o u v : List Word)
    (h : e.length = o.length) (g : u.length = v.length) :
    Step (dispatch scalar) (batchArg (k+1) m (weave e o) (weave u v))
      (tag true (join (batchArg k m o v) (spec k m ++ rows e,true::false::rows u)))
      (420*(k+m+1)+140*(mass e+mass o+mass u+mass v)) := by
  have a := (batchLeft_step k m e o h).both (batchRight_step u v g)
  have b := choose_step (z := batchLeaf) (o := batchStart)
    true ((Step.pop _ false).seq (a.seq ((Step.push _ true).seq (Step.push _ true))))
  simp only [batchArg,join,spec,unary_succ,List.cons_append,List.append_assoc] at b ⊢
  apply (choose_step (z := scalar) (o := batchBody) true b).mono
  omega

theorem returnLeaf (post : Cmd) {m : ℕ} (x y : RingAt m) :
    Step (returnTo post) (number (x.val*y.val) ++ (unary m ++ [false]),[false,false,false])
      (tag false (rows [coeff (x*y)],[])) (2700*m+4500) := by
  have hx : x.val ≤ 2^m := Nat.le_of_lt_succ x.val_lt
  have hy : y.val ≤ 2^m := Nat.le_of_lt_succ y.val_lt
  have hz := Nat.mul_le_mul hx hy
  have sz := Nat.size_le_size hz
  rw [← pow_add, Nat.size_pow] at sz
  have a := ((sendWord_step (ticks m)).bury (x.val*y.val).bits).extend [false] [false]
  simp only [List.append_nil, List.nil_append, List.append_assoc, ticks_length,
    Nat.size_eq_bits_len] at a
  have b := (reduceProduct_step m _ hz).extend [false] [false]
  rw [← ZMod.val_mul,List.nil_append] at b
  have f := a.seq (b.seq ((Step.rightPop _ [] false).seq
    ((Step.push _ true).seq (Step.push _ false))))
  have g := chooseR_step (z := reduceLeaf) (o := post) false f
  exact (chooseR_step (z := chooseR reduceLeaf post) (o := chooseR batchNext batchFinish)
    false g).mono (by omega)

theorem returnBatch (post : Cmd) (k m : ℕ) (z x y : List Word) :
    Step (returnTo post) (rows z ++ (spec k m ++ rows x),true::false::rows y)
      (tag true (join (batchArg k m x y) (rows z,[true,true])))
      (110*(k+m+1)+102*(mass z+mass x+mass y)+4) := by
  have a := chooseR_step (z := batchNext) (o := batchFinish) false (batchNext_step k m z x y)
  exact (chooseR_step (z := chooseR reduceLeaf post) (o := chooseR batchNext batchFinish)
    true a).mono (by omega)

theorem finishBatch (post : Cmd) (e o : List Word) (h : e.length = o.length) :
    Step (returnTo post) (rows e ++ rows o,[true,true])
      (tag false (rows (weave e o),[])) (110*(mass e+mass o)+6) := by
  have a := chooseR_step (z := batchNext) (o := batchFinish)
    true ((reunite_step e o h).seq (Step.push _ false))
  exact (chooseR_step (z := chooseR reduceLeaf post) (o := chooseR batchNext batchFinish)
    true a).mono (by omega)

end EntropyFiber.Multiply.Stack
