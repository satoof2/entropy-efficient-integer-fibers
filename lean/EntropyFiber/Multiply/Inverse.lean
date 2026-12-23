module

public import EntropyFiber.Multiply.Carry

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

theorem vec_neg {m n : ℕ} (a : Fin (n+1) → RingAt m) :
    vec (fun i => a (-i)) = coeff (a 0) :: (vec (fun i : Fin n => a i.succ)).reverse := by
  rw [vec_cons,neg_zero]
  congr 1
  unfold vec
  apply List.ext_getElem
  · simp
  intro i h h'
  rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
  simp only [List.length_ofFn]
  congr 2
  apply Fin.ext
  rw [Fin.val_neg,ite_eq_right (Fin.succ_ne_zero _),Fin.val_succ,Fin.val_succ]
  simp only [List.length_ofFn] at h ⊢
  omega

/-- Inversion fixes the constant coefficient and reverses the rest. -/
def invertIndex := pop 0 ;; under readWord (push 1 false ;; reverseRows) ;;
  sendWord ;; push 1 true

theorem invertIndex_step {m n : ℕ} [NeZero n] (a : Fin n → RingAt m) :
    Step invertIndex (rows (vec a),[]) ([],rows (vec fun i => a (-i))) (80*mass (vec a)+10) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let l := vec (fun i : Fin n => a i.succ)
    have b := ((Step.rightPush (rows l) [] false).seq (reverseRows_step l [])).bury (coeff (a 0))
    rw [List.append_nil,List.append_nil] at b
    have c := (sendWord_step (coeff (a 0))).right (rows l.reverse)
    rw [List.nil_append] at c
    rw [vec_neg, vec_cons, rows_cons, rows_cons]
    apply ((Step.pop _ true).seq (b.seq (c.seq (Step.rightPush _ _ true)))).mono
    rw [mass_cons]
    unfold l
    omega

def subtractUnary := sendWord ;; cut ;; eraseWord

theorem subtractUnary_step (k m : ℕ) :
    Step subtractUnary (spec k m,[]) (unary (m-k),[]) (139*k+69) := by
  have a := pass_step (ticks k) (unary m) []
  rw [List.append_nil,ticks_length] at a
  have b := (eraseWord_step (padded k (ticks m))).left (wrap ((ticks m).drop k))
  rw [List.nil_append,padded_length] at b
  have h := a.seq ((cut_step k (ticks m)).seq b)
  rw [show (ticks m).drop k = ticks (m-k) by simp [ticks]] at h
  exact h.mono (by omega)

def inverseHead := expand ;; under readWord dupWord ;; subtractUnary

theorem inverseHead_step (w k : ℕ) :
    Step inverseHead (spec w k,[]) (spec (4*w-k) (4*w),[]) (1500*w+260*k+430) := by
  have a := (dupWord_step (ticks (4*w))).bury (ticks k)
  have b := (subtractUnary_step k (4*w)).left (unary (4*w))
  simp only [spec, List.append_assoc, ticks_length] at a b
  exact ((expand_step w k).seq (a.seq b)).mono (by omega)

def carryHead := dupWord ;; under readWord inverseHead ;; under readThree (push 0 false)

theorem carryHead_step (w k : ℕ) :
    Step carryHead (spec w k,[]) (header w (4*w-k) (4*w) ++ number 0,[])
      (2250*w+260*k+630) := by
  have a := (dupWord_step (ticks w)).left (unary k)
  have b := (inverseHead_step w k).bury (ticks w)
  have c := (header_read w (4*w-k) (4*w)).under_step (Step.push ([],[]) false)
  simp only [List.append_nil,List.append_assoc,header_len,ticks_length] at a b c
  exact (a.seq (b.seq c)).mono (by omega)

def untransform := (expand ;; under readWord putOne) ;; fftCmd ;; invertIndex

theorem untransform_step (t : ℕ) (a : Fin (Width t) → FermatRing (t+2)) :
    Step untransform (plan t ++ rows (vec a),[])
      ([],rows (vec fun i => fft (k := t+2+1) 1 a (-i)))
      (fftTime (t+2+1) (2^(t+2)) + 1000*(2^(t+2)+1)*Width t) := by
  let k := t+2+1
  let m := 2^(t+2)
  have h : 1*2^(t+2+1) ≤ 2*2^(t+2) := by rw [one_mul,pow_succ,Nat.mul_comm]
  have b := (putOne_step (unary m) []).bury (ticks k)
  have s := expand_step (2^t) k
  rw [← ring_width] at s
  have p := (s.seq b).left (rows (vec a))
  have r := fftCmd_step (k := t+2+1) 1 a h
  have z := invertIndex_step (fft (k := t+2+1) 1 a)
  have e := p.seq (r.seq z)
  apply e.mono
  have := vec_mass (fft (k := t+2+1) 1 a)
  rw [ticks_length]
  have ht : t < 2^t := Nat.lt_two_pow_self
  unfold k
  change mass _ ≤ (2*2^(t+2)+4)*Width t+1 at this
  generalize mass _ = M at this ⊢
  rw [row_count,ring_width] at this ⊢
  nlinarith


theorem plan_read (t : ℕ) : Read readTwo (plan t) (250*2^t) := by
  apply (spec_read _ _).mono
  have h : t < 2^t := Nat.lt_two_pow_self
  omega

theorem plan_len (t : ℕ) : (plan t).length ≤ 10*2^t := by
  rw [plan, spec_len]
  have h : t < 2^t := Nat.lt_two_pow_self
  omega

theorem dupPlan_step (t : ℕ) :
    Step (duplicate readTwo) (plan t,[]) (plan t ++ plan t,[]) (600*2^t) := by
  apply (plan_read t).duplicate_step.mono
  have := plan_len t
  have : 0 < 2^t := by positivity
  omega

theorem Step.buryPlan {p : Cmd} {a b x y : Word} {u : ℕ} (h : Step p (a,b) (x,y) u)
    (t : ℕ) : Step (under readTwo p) (plan t ++ a,b) (plan t ++ x,y) (u+300*2^t) := by
  apply ((plan_read t).under_step h).mono
  have := plan_len t
  have : 0 < 2^t := by positivity
  omega

theorem rebuild_eq (t : ℕ) (a : Fin (Width t) → FermatRing (t+2)) :
    weight (2^t) (2^(t+2)-(t+2+1)) (fun i => fft (k := t+2+1) 1 a (-i)) =
      rebuild t a := by
  simp only [weight, scaled, fft, pow_one, rebuild, cachedRadix_eq, fermatInv]
  rfl

def inverseCmd := duplicate readTwo ;; under readTwo untransform ;; carryHead ;; carryCmd

theorem inverseCmd_step (t : ℕ) (a : Fin (Width t) → FermatRing (t+2)) :
    Step inverseCmd (plan t ++ rows (vec a),[]) (number (rebuild t a),[])
      (fftTime (t+2+1) (2^(t+2)) + 20000*(2^(t+2)+1)*Width t) := by
  let b := fun i => fft (k := t+2+1) 1 a (-i)
  have f := (dupPlan_step t).left (rows (vec a))
  rw [List.append_assoc] at f
  have g := (untransform_step t a).buryPlan t
  rw [List.append_nil] at g
  have h := (carryHead_step (2^t) (t+2+1)).right (rows (vec b))
  rw [← ring_width,List.nil_append] at h
  have r := carryCmd_step (m := 2^(t+2)) (2^t) (2^(t+2)-(t+2+1))
    (by positivity) (by rw [ring_width]; omega) (Nat.sub_le _ _) b
  rw [rebuild_eq t a] at r
  apply (f.seq (g.seq (h.seq r))).mono
  have ht : t < 2^t := Nat.lt_two_pow_self
  change _ + (_ + (_ + 12000*(2^(t+2)+1)*(Width t+1))) ≤ _
  rw [row_count, ring_width]
  nlinarith

end EntropyFiber.Multiply.Stack
