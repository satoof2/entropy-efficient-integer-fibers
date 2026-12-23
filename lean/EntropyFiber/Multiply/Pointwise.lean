module

public import EntropyFiber.Multiply.Batch

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd

/-- A uniform bound even for zero, short operands and high zero padding. -/
def ScalarSpec (scalar post : Cmd) (n T : ℕ) : Prop :=
  ∀ x y : Word, x.length ≤ n → y.length ≤ n →
    Task (dispatch scalar) (returnTo post) false (mulArg n x y)
      (number (value x*value y),[]) T

def batchTime (k m T : ℕ) := 2^k*T + 10000*(k+1)*((m+1)*2^k)

theorem batchTime_succ (k m T : ℕ) :
    batchTime (k+1) m T = batchTime k m T + batchTime k m T + 20000*((m+1)*2^k) := by
  unfold batchTime
  rw [pow_succ]; ring

theorem vec_space {k m : ℕ} (a : Fin (2^k) → RingAt m) :
    mass (vec a) ≤ 5*((m+1)*2^k) := by
  have hn : 0 < 2^k := by positivity
  have := vec_mass a
  nlinarith

theorem batch_task {scalar post : Cmd} {m T : ℕ} (hs : ScalarSpec scalar post (m+1) T)
    (k : ℕ) (a b : Fin (2^k) → RingAt m) :
    Task (dispatch scalar) (returnTo post) false (batchArg k m (vec a) (vec b))
      (rows (vec fun i => a i*b i),[]) (batchTime k m T) := by
  induction k with
  | zero =>
    let x := a 0
    let y := b 0
    have call := (hs (coeff x) (coeff y) (coeff_len _) (coeff_len _)).frame
      (unary m ++ [false],[false,false,false])
    simp only [join,List.nil_append,coeff,value_bits] at call
    have ret := Task.done (enter := dispatch scalar) (resume := returnTo post)
      (b := true) (returnLeaf post x y)
    have h := Task.spawn (b := false) (dispatchLeaf scalar m (coeff x) (coeff y)) call ret
    simp only [vec_cons,vec_nil]
    apply h.mono
    have := coeff_len x
    have := coeff_len y
    simp only [batchTime,pow_zero]
    omega
  | succ k ih =>
    let e := even a
    let o := odd a
    let u := even b
    let v := odd b
    let z := fun i => o i*v i
    let r := fun i => e i*u i
    have start := dispatchBatch scalar k m (vec e) (vec o) (vec u) (vec v)
      (by simp [vec]) (by simp [vec])
    have first := (ih o v).frame (spec k m ++ rows (vec e),true::false::rows (vec u))
    have second := (ih e u).frame (rows (vec z),[true,true])
    simp only [join,List.nil_append] at first second
    have last := Task.done (enter := dispatch scalar) (resume := returnTo post)
      (b := true) (finishBatch post (vec r) (vec z) (by simp [vec]))
    have mid := Task.spawn (b := true) (returnBatch post k m (vec z) (vec e) (vec u)) second last
    rw [vec_split a,vec_split b,vec_split,batchTime_succ]
    apply (Task.spawn (b := false) start first mid).mono
    have := vec_space e
    have := vec_space o
    have := vec_space u
    have := vec_space v
    have := vec_space z
    have := vec_space r
    have hk : k < 2^k := Nat.lt_two_pow_self
    have hkm : k+m+1 ≤ 2*((m+1)*2^k) := by
      nlinarith only [hk,Nat.le_mul_of_pos_right m (by omega : 0 < 2^k)]
    omega

end EntropyFiber.Multiply.Stack
