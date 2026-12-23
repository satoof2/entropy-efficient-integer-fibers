module
import EntropyFiber.Entropy

namespace EntropyFiber.Test
open EntropyFiber.Exact
variable {s m : ℕ} {A : Model s m} {w : RatWeights m} {b : RHS s}
    {B : Limits} {R : Run (Outcome m)} {x : Point m}

example (h : A.fiber b = ∅) : TheoremB A w B b R :=
  fun hn => (hn.ne_empty h).elim

example (h : A.fiber b = {x}) (hn : (A.fiber b).Nonempty)
    {t : Trace (Outcome m)} (ht : R.leaf [] = some t) :
    A.entropy w.toReal b hn = 0 ∧ R.mean (fun u _ => u.length) 0 :=
  ⟨A.entropy_singleton _ _ hn h, by simpa using Run.mean_of_nil ht (fun u _ => (u.length : ℝ))⟩

-- A positive-dimensional face may still contain only one lattice point.
example (F : Face A b) (_hd : 0 < F.dim) (h : A.fiber b = {x})
    (ha : TheoremA A w B b R) (hu : Upper A w B.overhead b R) :
    ∃ E, R.mean (fun u _ => u.length) E ∧ 0 ≤ E ∧ E ≤ B.overhead := by
  have hn : (A.fiber b).Nonempty := by simp [h]
  simpa only [A.entropy_singleton w.toReal b hn h, zero_add] using (joint_of_upper ha hu).2 hn

#print axioms Contract.split_bits
#print axioms upper_of_billed
#print axioms upper_of_det
#print axioms overhead_nonneg
#print axioms joint_of_upper
#print axioms theoremAB_of_rest
#print axioms upper_of_start
#print axioms theoremAB
end EntropyFiber.Test
