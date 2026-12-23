module
public import EntropyFiber.Entropy
public import EntropyFiber.Refined
public import EntropyFiber.Proximity
public import EntropyFiber.Modes

/- Chapter 3 and Proposition 9.1. Explicit @ applications check the full
   argument list, including implicit parameters and instance arguments. -/
namespace EntropyFiber.Audit

example : ∀ {s m : ℕ} (A : Model s m) (w : RatWeights m),
    TheoremAB (bitMachine s m) A w := @Exact.theoremAB

example : ∀ {s m : ℕ} (A : Model s m) (w : Weights m),
    TheoremC A w := @Proximity.theoremC

example : ∀ {s m : ℕ} (A : Model s m) (w : RatWeights m),
    AllModes (bitMachine s m) A w := @Modes.allModes_bitMachine

example : ∀ {s m : ℕ} (A : Model s m) (w : RatWeights m),
    TheoremD (bitMachine s m) A w := @Refined.theoremD

end EntropyFiber.Audit
