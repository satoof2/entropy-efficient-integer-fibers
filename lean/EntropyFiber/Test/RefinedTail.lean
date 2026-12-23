import EntropyFiber.RefinedTail

namespace EntropyFiber.RefinedTail
#check tail_exists
#print axioms tree_runs
#print axioms trunc_axis
#print axioms shift_axis
#print axioms geo_axis
#print axioms seq_exec
#print axioms tail_exists

-- The only axis is shifted when d = 1.
example : ∃ (C : ℕ) (p : Cmd), ∀ u (t : Trace (Point 1)),
    (Mixture.seq (Mixture.Setup.axisAct 1 0) 1 0).leaf u = some t →
    ∃ n, Cmd.Exec p (fun _ => []) u n 0
      (Choice.bank ((List.ofFn t.output).flatMap Choice.unary).reverse []) ∧
      n ≤ C * (1 + t.steps + ∑ k, t.output k) := by
  obtain ⟨C,P,h⟩ := tail_exists 1 1 (by decide)
  exact ⟨C,P 0,h 0⟩

-- A singleton truncated choice still uses the actual selector.
example : ∃ C p, Axis (Mixture.Setup.truncAct 1) C p := trunc_axis (by decide)
end EntropyFiber.RefinedTail
