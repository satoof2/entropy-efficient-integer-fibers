module

public import EntropyFiber.Core
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

namespace EntropyFiber
noncomputable section
variable {s m : ℕ} {M : Model s m} {b : RHS s}

def Model.realFeasible (A : Model s m) (rhs : RHS s) (x : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (A.A.map Int.cast).mulVec x = fun i => (rhs i : ℝ)

structure Face (A : Model s m) (rhs : RHS s) where
  I : Finset (Fin m)
  inhabited : ∃ x, A.realFeasible rhs x
  active : ∀ i, i ∈ I ↔ ∃ x, A.realFeasible rhs x ∧ 0 < x i

def Face.dim (F : Face M b) : ℕ :=
  F.I.card - (Matrix.of fun i (j : ↥F.I) => (M.A i j.val : ℝ)).rank

def phi (F : Face M b) (w : Weights m) (x : Fin m → ℝ) : ℝ :=
  ∑ i ∈ F.I, (x i * Real.log (x i / w.val i) - x i)

structure Fit (F : Face M b) (w : Weights m) where
  a : Fin m → ℝ
  feasible : M.realFeasible b a
  minimum : ∀ x, M.realFeasible b x → phi F w a ≤ phi F w x

def IsMode (A : Model s m) (w : Weights m) (rhs : RHS s) (y : Point m) : Prop :=
  y ∈ A.fiber rhs ∧ ∀ z ∈ A.fiber rhs, q w z ≤ q w y

abbrev Move (m : ℕ) := Fin m → ℤ

def Face.kernel (F : Face M b) (g : Move m) : Prop :=
  M.A.mulVec g = 0 ∧ ∀ i, i ∉ F.I → g i = 0

def Circuit (F : Face M b) (g : Move m) : Prop :=
  F.kernel g ∧ g ≠ 0 ∧ Finset.univ.gcd (fun i => (g i).natAbs) = 1 ∧
  ∀ h, F.kernel h → h ≠ 0 → (∀ i, g i = 0 → h i = 0) → ∀ i, h i = 0 → g i = 0

def CircuitMax (F : Face M b) (c : ℕ) : Prop :=
  (∀ g, Circuit F g → ∀ i, (g i).natAbs ≤ c) ∧
  ∃ g, Circuit F g ∧ ∃ i, (g i).natAbs = c

def TheoremC (A : Model s m) (w : Weights m) : Prop :=
  ∀ rhs (F : Face A rhs), ∃ a : Fit F w,
    (F.dim = 0 → ∀ y ∈ A.fiber rhs, ∀ i, (y i : ℝ) = a.a i) ∧
    (0 < F.dim → ∃ c, CircuitMax F c ∧ ∀ y, IsMode A w rhs y →
      ∀ i, |(y i : ℝ) - a.a i| < ((F.dim * c : ℕ) : ℝ))

/-- Columns are the composed generators BU in original cell coordinates. -/
structure Fan (F : Face M b) where
  count : ℕ
  ray : Fin count → Fin F.dim → Move m
  kernel : ∀ j i, F.kernel (ray j i)
  compatible : ∀ j i k h, 0 ≤ ray j i h * ray j k h
  basis : ∀ j g, F.kernel g → ∃! z : Fin F.dim → ℤ, ∀ h, g h = ∑ i, z i * ray j i h
  cover : ∀ g, F.kernel g → ∃ j, ∃ k : Point F.dim, ∀ h, g h = ∑ i, (k i : ℤ) * ray j i h

variable {F : Face M b} {G : Fan F}

structure Widths (fan : Fan F) where
  exponent : Fin fan.count → Fin F.dim → ℕ

def Widths.n (W : Widths G) (j : Fin G.count) (i : Fin F.dim) := 2 ^ W.exponent j i

def inputLength (rhs : RHS s) : ℕ := ∑ i, (1 + max 1 (rhs i).natAbs.size)

structure Budget where
  factor : ℝ
  positive : 0 < factor
  degree : ℕ

def Budget.soft (B : Budget) (L : ℕ) : ℝ := B.factor * L * Real.log (2 + L) ^ B.degree

def shifted (y : Point m) (j : Fin G.count) (k : Point F.dim) : Move m :=
  fun h => y h + ∑ i, (k i : ℤ) * G.ray j i h

def ratio (w : Weights m) (y : Point m) (x : Move m) : ℝ :=
  if ∀ h, 0 ≤ x h then q w (fun h => (x h).toNat) / q w y else 0

/-- Input to the certified subroutine. Its implementation belongs to ticket 30. -/
structure Corner (W : Widths G) where
  j : Fin G.count
  k : Point F.dim
  p : ℕ
  positive : 1 ≤ p

def Corner.K {W : Widths G} (c : Corner W) := ∑ i, c.k i / W.n c.j i

structure IntervalResult where
  lo : ℚ
  hi : ℚ
  steps : ℕ

def CornerSpec {W : Widths G} (w : Weights m) (y : Point m) (B : Budget) (degree : ℕ)
    (c : Corner W) (r : IntervalResult) : Prop :=
  let x := shifted (G := G) y c.j c.k
  let z := 2 ^ c.K * ratio w y x
  let v := c.p + c.K + 2
  0 ≤ r.lo ∧ (r.lo : ℝ) ≤ z ∧ z ≤ r.hi ∧ r.hi ≤ 1 ∧
  r.hi - r.lo ≤ 1 / 2 ^ (c.p + 4) ∧
  ((∃ i, x i < 0) → r.lo = 0 ∧ r.hi = 0) ∧
  (r.steps : ℝ) ≤ (v : ℝ) ^ degree * B.soft (inputLength b + v)

/-- A trace ends exactly at the last consumed bit. All costs include failed attempts. -/
structure Trace (α : Type) where
  output : α
  steps : ℕ
  proposals : ℕ

structure Run (α : Type) where
  leaf : List Bool → Option (Trace α)
  terminal : ∀ u t, leaf u = some t → ∀ v : List Bool, v ≠ [] → leaf (u ++ v) = none

/-- Ticket 05 supplies concrete finite code and its semantics before final closure. -/
structure Machine (n d : ℕ) where
  Sampler : Type
  Enumerator : Type
  sample : Sampler → RHS n → Run (Outcome d)
  enumerate : Enumerator → RHS n → Run (List (Point d))

/-- HasSum also demands convergence, including for unbounded resource counters. -/
def Run.mean {α : Type} (r : Run α) (f : List Bool → Trace α → ℝ) (a : ℝ) : Prop :=
  HasSum (fun u => match r.leaf u with
    | none => (0 : ℝ)
    | some t => f u t / 2 ^ u.length) a

def Run.event {α : Type} (r : Run α) (P : Trace α → Prop) (a : ℝ) : Prop := by
  classical
  exact r.mean (fun _ t => if P t then 1 else 0) a

structure Limits where
  time : Budget
  trials : ℝ
  overhead : ℝ

def TheoremA (A : Model s m) (w : RatWeights m) (B : Limits)
    (rhs : RHS s) (r : Run (Outcome m)) : Prop :=
  r.mean (fun _ _ => 1) 1 ∧
  (∀ u t, r.leaf u = some t → (t.output = none ↔ A.fiber rhs = ∅)) ∧
  (∀ h : (A.fiber rhs).Nonempty, ∀ x,
    r.event (fun t => t.output = some x) (A.prob w.toReal rhs h x)) ∧
  (∃ T, r.mean (fun _ t => t.steps) T ∧ T ≤ B.time.soft (inputLength rhs)) ∧
  (∃ N, r.mean (fun _ t => t.proposals) N ∧ N ≤ B.trials)

def TheoremB (A : Model s m) (w : RatWeights m) (B : Limits)
    (rhs : RHS s) (r : Run (Outcome m)) : Prop :=
  ∀ h : (A.fiber rhs).Nonempty, ∃ E, r.mean (fun u _ => u.length) E ∧
    A.entropy w.toReal rhs h ≤ E ∧ E ≤ A.entropy w.toReal rhs h + B.overhead

def Joint (A : Model s m) (w : RatWeights m) (B : Limits)
    (rhs : RHS s) (r : Run (Outcome m)) : Prop :=
  TheoremA A w B rhs r ∧ TheoremB A w B rhs r

variable (machine : Machine s m) (A : Model s m) (w : RatWeights m)

def TheoremAB : Prop :=
  ∃ (p : machine.Sampler) (B : Limits), ∀ rhs, Joint A w B rhs (machine.sample p rhs)

def AllModes : Prop :=
  ∃ (p : machine.Enumerator) (B : Budget), ∀ rhs, ∃ t,
    (machine.enumerate p rhs).leaf [] = some t ∧ (t.steps : ℝ) ≤ B.soft (inputLength rhs) ∧
    t.output.Nodup ∧ ∀ y, y ∈ t.output ↔ IsMode A w.toReal rhs y

def Refined (ε : ℝ) (rhs : RHS s) (r : Run (Outcome m)) : Prop :=
  ((A.fiber rhs = ∅ ∨ ∃ F : Face A rhs, F.dim = 0) →
    ∃ t, r.leaf [] = some t ∧ t.proposals = 0) ∧
  ((A.fiber rhs).Nonempty → ∀ F : Face A rhs, 0 < F.dim →
    (∀ u t, r.leaf u = some t → 0 < t.proposals) ∧
    ∃ a, r.event (fun t => t.proposals = 1) a ∧ 1 - ε ≤ a)

/-- The envelope constant and certified routine are derived for the fixed model
in 22 and 30. Acceptance is measured on the actual first proposal. -/
def TheoremD : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (p : machine.Sampler) (B : Limits), ∀ rhs,
    let r := machine.sample p rhs
    Joint A w B rhs r ∧ Refined A ε rhs r

end
end EntropyFiber
