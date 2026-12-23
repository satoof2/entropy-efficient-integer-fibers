module

public import EntropyFiber.Multiply.Pointwise
public import EntropyFiber.Multiply.Inverse

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

theorem rebuild_product (t x y : ℕ) :
    rebuild t (fun i => forward t x i * forward t y i) = blockProduct t x y := by
  simp only [forward_eq, rebuild, cachedRadix_eq, blockProduct, spectralProduct]

def footprint (t : ℕ) := (2^(t+2)+1)*Width t

theorem footprint_lower (t : ℕ) : 2^t ≤ footprint t := by
  unfold footprint
  rw [row_count,ring_width]
  exact (show 2^t ≤ 8*2^t by omega).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem vec_footprint (t : ℕ) (a : Fin (Width t) → FermatRing (t+2)) :
    mass (vec a) ≤ 5*footprint t := vec_space (k := t+2+1) a

def forwardPair := fork readTwo ;; duplicate readTwo ;;
  under readTwo (forwardCmd ;; flip forwardCmd)

theorem forwardPair_step (t : ℕ) (x y : Word) (hx : x.length ≤ 2^t*2^t)
    (hy : y.length ≤ 2^t*2^t) :
    Step forwardPair (plan t ++ wrap x, wrap y)
      (plan t ++ rows (vec (forward t (value x))),rows (vec (forward t (value y))))
      (2*fftTime (t+2+1) (2^(t+2)) + 5300*footprint t) := by
  have a := (plan_read t).fork_step.extend (wrap x) (wrap y)
  have b := (dupPlan_step t).extend (wrap x) (plan t ++ wrap y)
  have c := ((forwardCmd_step t x hx).both (forwardCmd_step t y hy)).buryPlan t
  simp only [List.append_assoc,List.nil_append] at b
  apply (a.seq (b.seq c)).mono
  have := plan_len t
  have := footprint_lower t
  have : 0 < 2^t := by positivity
  unfold footprint at *
  rw [Nat.mul_assoc 2000 _ (Width t)]
  omega

/-- Keep a copy of the original plan behind the first transform for reconstruction. -/
def planBehind := duplicate readTwo ;; expand ;; under readTwo (swapTop readTwo readRows)

theorem planBehind_step (t : ℕ) (l : List Word) :
    Step planBehind (plan t ++ rows l,[])
      ((spec (t+2+1) (2^(t+2)) ++ rows l) ++ plan t,[]) (3600*2^t + 51*mass l) := by
  have a := (dupPlan_step t).left (rows l)
  have b := (expand_step (2^t) (t+2+1)).left (plan t ++ rows l)
  rw [← ring_width] at b
  have c := (spec_read (t+2+1) (2^(t+2))).under_step
    (swap_step (plan_read t) (readRows_step l))
  rw [spec_len] at c
  rw [List.append_assoc] at a ⊢
  apply (a.seq (b.seq c)).mono
  have := plan_len t
  have : t < 2^t := Nat.lt_two_pow_self
  rw [ring_width]
  unfold mass
  omega

def prepareBatch := (planBehind ;; flip (markAfter readRows false true)) ;;
  push 0 true ;; push 0 true

theorem prepareBatch_step (t : ℕ) (x y : Fin (Width t) → FermatRing (t+2)) :
    Step prepareBatch (plan t ++ rows (vec x),rows (vec y))
      (tag true (join (batchArg (t+2+1) (2^(t+2)) (vec x) (vec y)) (plan t,[false,true])))
      (4200*footprint t) := by
  have a := (planBehind_step t (vec x)).both (markRows_step (vec y) false true)
  simp only [batchArg,join,List.cons_append]
  apply (a.seq ((Step.push _ true).seq (Step.push _ true))).mono
  have := footprint_lower t
  have := vec_footprint t x
  have := vec_footprint t y
  have : 0 < 2^t := by positivity
  omega

def layerStart := forwardPair ;; prepareBatch
def layerPost := swapTop readRows readTwo ;; inverseCmd ;; push 0 false

theorem layerStart_step (t : ℕ) (x y : Word) (hx : x.length ≤ 2^t*2^t)
    (hy : y.length ≤ 2^t*2^t) :
    Step layerStart (plan t ++ wrap x,wrap y)
      (tag true (join (batchArg (t+2+1) (2^(t+2))
        (vec (forward t (value x))) (vec (forward t (value y)))) (plan t,[false,true])))
      (2*fftTime (t+2+1) (2^(t+2)) + 9500*footprint t) := by
  exact ((forwardPair_step t x y hx hy).seq (prepareBatch_step _ _ _)).mono (by omega)

theorem layerPost_step (t : ℕ) (a : Fin (Width t) → FermatRing (t+2)) :
    Step (returnTo layerPost) (rows (vec a) ++ plan t,[false,true])
      (tag false (number (rebuild t a),[]))
      (fftTime (t+2+1) (2^(t+2)) + 21000*footprint t) := by
  have f := swap_step (readRows_step (vec a)) (plan_read t)
  have g := chooseR_step (z := reduceLeaf) (o := layerPost)
    true (f.seq ((inverseCmd_step t a).seq (Step.push _ false)))
  apply (chooseR_step (z := chooseR reduceLeaf layerPost)
    (o := chooseR batchNext batchFinish) false g).mono
  have := vec_footprint t a
  have := plan_len t
  have := footprint_lower t
  have : 0 < 2^t := by positivity
  unfold mass footprint at *
  rw [Nat.mul_assoc 20000 _ (Width t)]
  omega


def scalarBody (prep small : Cmd) := prep ;; choose small layerStart

def localTime (t : ℕ) := 200000*(t+2+1+1)*footprint t

theorem layer_cost (t U T : ℕ) :
    U + (2*fftTime (t+2+1) (2^(t+2)) + 9500*footprint t + 2) + 2 + 7 +
        batchTime (t+2+1) (2^(t+2)) T +
        (fftTime (t+2+1) (2^(t+2)) + 21000*footprint t + 7) ≤
      U + Width t*T + localTime t := by
  have h : 1 ≤ footprint t := (Nat.one_le_pow _ _ (by decide)).trans (footprint_lower t)
  have f : 0 ≤ t*footprint t := Nat.zero_le _
  unfold batchTime fftTime localTime footprint Width at *
  nlinarith only [h,f]

/-- One full recursive layer. Every slot invokes the same scalar procedure
at the smaller, fixed capacity, regardless of its actual residue length. -/
theorem layer_task {prep small : Cmd} {n U T : ℕ}
    (hp : Step prep (unary n,[]) (tag true (plan (blockLevel n),[])) U)
    (hs : ScalarSpec (scalarBody prep small) layerPost (childBits n) T) :
    ScalarSpec (scalarBody prep small) layerPost n
      (U + slots n*T + localTime (blockLevel n)) := by
  intro x y hx hy
  let t := blockLevel n
  have cap : n ≤ 2^t*2^t := by
    rw [← pow_add]
    apply (Nat.size_le.mp (le_refl n.size)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold t blockLevel
    omega
  let a := forward t (value x)
  let b := forward t (value y)
  have hc : childBits n = 2^(t+2)+1 := by rw [ring_width]; rfl
  rw [hc] at hs
  have call := (batch_task hs (t+2+1) a b).frame (plan t,[false,true])
  simp only [join,List.nil_append] at call
  have last := layerPost_step t (fun i => a i*b i)
  have he : rebuild t (fun i => a i*b i) = value x * value y :=
    (rebuild_product t _ _).trans (blockProduct_correct t _ _
      (blockLevel_fits _ n ((word_size x).trans hx))
      (blockLevel_fits _ n ((word_size y).trans hy)))
  rw [he] at last
  have post := Task.done (enter := dispatch (scalarBody prep small)) (resume := returnTo layerPost)
    (b := true) last
  have beginLayer := layerStart_step t x y (hx.trans cap) (hy.trans cap)
  have f := hp.extend (wrap x) (wrap y)
  simp only [List.cons_append,List.nil_append] at f
  have g := f.seq (choose_step (z := small) (o := layerStart) true beginLayer)
  have h := choose_step (z := scalarBody prep small) (o := batchBody) false g
  rw [slots_eq]
  exact (Task.spawn (b := false) h call post).mono (layer_cost t U T)

end EntropyFiber.Multiply.Stack
