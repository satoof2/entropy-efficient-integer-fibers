import EntropyFiber.RefinedFinish

namespace EntropyFiber.RefinedFinish
open Cmd Sampler
variable {s m : ℕ} {A : Model s m}

example (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m))
    (M : ℕ) (probe : Cmd) :
    ∃ (Q : Cmd) (R : Budget) (e : ℕ),
      ∀ {b : RHS s} (F : Face A b) (_ : F.I = I) {y : Point m}
        (_ : IsMode A w.toReal b y) (V : Widths (T.fan F))
        (_ : ∀ j i, V.exponent j i ≤ (T.widths w.toReal F y).exponent j i)
        (O : Corner V → IntervalResult) (j : Fin (T.fan F).count) (t : Point F.dim)
        (_ : ProbeRuns O j t probe (Stage.Ready V y j t))
        (σ : Store) (L S : ℕ)
        (_ : PrefixState V j 0 [] σ) (_ : Stage.Ready V y j t 0 σ)
        (_ : σ (2*F.dim+1) ≠ []) (_ : ∀ i, M ≤ i → σ i = [])
        (_ : ∀ i, (σ i).length ≤ L) (_ : 1 + ∑ i, t i ≤ S)
        (u v : List Bool) (z : Trace (Decision.DecisionOut F.dim))
        (o : Trace (Option (V.Address j))),
        (Decision.decisionRun O j t).leaf u = some z →
        (Decision.complete V j z.output).leaf v = some o →
        z.output.depth ≤ S →
        (∀ a, o.output = some a →
          0 < Trial.threshold (T.widths w.toReal F y) w.toReal y
            (j, V.tuple j t (fun i => a i))) →
        ∃ (τ : Store) (n : ℕ), Exec Q σ (u ++ v) n 0 τ ∧
          τ 0 = (Code.option (Code.point m)).enc (recover V y j t o.output) ∧
          (n : ℝ) ≤ (e : ℝ) * ((z.steps : ℝ) + L) +
            (S : ℝ) * R.soft (inputLength b + S) := finish_exists T w I M probe

#check finish_exists
#print axioms input_bound
#print axioms move
#print axioms move_cost
#print axioms absorb
#print axioms finish_exists
end EntropyFiber.RefinedFinish
