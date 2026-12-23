module

public import EntropyFiber.Multiply.Capacity
public import EntropyFiber.Multiply.School
public import EntropyFiber.Multiply.Layer

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

def scalar := scalarBody prep (school ;; push 0 false)

/-- The two modes (a scalar product and a batch of products) use a single
finite program. The transform and the loop scheduler have no size parameter. -/
def engine := drive (dispatch scalar) (returnTo layerPost)

theorem localTime_bound (n : ℕ) (h : 16 ≤ n.size) :
    2100*(n+1) + localTime (blockLevel n) ≤ 65000000*(n*n.size^2) := by
  have hn := Nat.size_pos.mp (show 0 < n.size by omega)
  have hd : blockLevel n + 2 + 1 + 1 ≤ n.size := by unfold blockLevel; omega
  have hf : footprint (blockLevel n) ≤ 320*n := by
    rw [footprint,Width,← slots_eq, ring_width, Nat.mul_comm]
    exact batch_bits _ hn
  have hz : n ≤ n*n.size^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hb : n.size ≤ n.size^2 := Nat.le_self_pow (by decide) _
  have hc : localTime (blockLevel n) ≤ 64000000*(n*n.size^2) := by
    calc
      _ ≤ 200000*n.size^2*(320*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (hd.trans hb)) hf
      _ = _ := by ring
  omega

theorem scalar_small (n : ℕ) (hn : 0 < n) (h : n.size < 16) :
    ScalarSpec scalar layerPost n (65000000*(n*n)) := by
  intro x y hx hy
  have a := (prep_small n h).extend (wrap x) (wrap y)
  simp only [List.nil_append] at a
  have f := choose_step (z := school ;; push 0 false) (o := layerStart) false
    ((school_step x y n hx hy).seq (Step.push _ false))
  have g := choose_step (z := scalar) (o := batchBody) false (a.seq f)
  apply (Task.done (enter := dispatch scalar) (resume := returnTo layerPost) (b := false) g).mono
  nlinarith [Nat.le_mul_of_pos_right n hn]

theorem scalar_spec (n : ℕ) (hn : 0 < n) :
    ScalarSpec scalar layerPost n (65000000*treeCost n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [treeCost]
    split
    · next h =>
      have child := ih _ (child_lt _ h) (by unfold childBits; omega)
      have layer := layer_task (small := school ;; push 0 false) (prep_big n h) child
      intro x y hx hy
      apply (layer x y hx hy).mono
      rw [Nat.mul_add 65000000, Nat.mul_left_comm (slots n) 65000000]
      have := localTime_bound n h
      omega
    · next h => exact scalar_small n hn (by omega)

theorem engine_step (n : ℕ) (hn : 0 < n) (x y : Word) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    Step engine (mulArg n x y) (number (value x*value y),[]) (65000000*treeCost n+2) :=
  (scalar_spec n hn x y hx hy).run

theorem treeCost_ge (n : ℕ) : n ≤ treeCost n := by
  rw [treeCost]
  split
  · next h =>
      exact (Nat.le_mul_of_pos_right n (by positivity : 0 < n.size^2)).trans (Nat.le_add_left _ _)
  · by_cases h : n = 0
    · subst n; simp
    exact Nat.le_mul_of_pos_right _ (by omega)

end EntropyFiber.Multiply.Stack
