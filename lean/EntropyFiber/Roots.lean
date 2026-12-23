module

public import Mathlib.Tactic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import PaperLib.Algebra.Polynomial.SturmInterval
public import EntropyFiber.Division

@[expose] public section
namespace EntropyFiber.Roots

/-!
# Unit cells covering the real roots of a fixed-degree integer polynomial

The end-to-end result for Sections 9.10 and 9.11 is
`Fast.Thin.full_spec`. Use `Fast.Thin.indices d p` for the executable
list and `Fast.Thin.program d` for the verified binary-stack command.
An integer j represents the closed rational interval [j,j+1]. The output
may include empty cells. Repeated roots and roots closer than one unit
need no separation. `Fast.Port.compose` accepts coefficient registers in
the layout of the eliminant computation.

* `Fast.centers_spec` uses derivative recursion and integer Newton steps.
* `Fast.Machine` compiles the computation and accounts for all bit costs.
* `Fast.Thin.rank_order` proves the variation drop used to reduce the
  list to at most the actual degree. `Fast.Thin.programWith_runs` exposes
  the arithmetic parameters, instantiated in `Fast.Thin.program_runs`.
* The earlier Sturm, squarefree, quadratic and cluster procedures are
  independent reference algorithms. In particular the quasilinear bound
  concerns the Fast programs, not the depth-τ reference bisection tree.
-/

/-- Rational closed intervals; overlapping intervals are intentionally retained. -/
structure Interval where
  lo : ℚ
  hi : ℚ

def Interval.Contains (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Quarter-grid outward rounding. This is a reference function, not a cost claim. -/
def Interval.outward (I : Interval) : Interval :=
  ⟨(⌊4 * I.lo⌋ : ℚ) / 4, (⌈4 * I.hi⌉ : ℚ) / 4⟩

theorem outward_bounds (I : Interval) :
    I.outward.lo ≤ I.lo ∧ I.lo - 1/4 < I.outward.lo ∧
    I.hi ≤ I.outward.hi ∧ I.outward.hi < I.hi + 1/4 := by
  have h₁ := Int.floor_le (4 * I.lo)
  have h₂ := Int.lt_floor_add_one (4 * I.lo)
  have h₃ := Int.le_ceil (4 * I.hi)
  have h₄ := Int.ceil_lt_add_one (4 * I.hi)
  dsimp [Interval.outward]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem outward_contains (I : Interval) (x : ℝ) (h : I.Contains x) :
    I.outward.Contains x := by
  have hb := outward_bounds I
  have hl : (I.outward.lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hb.1
  have hu : (I.hi : ℝ) ≤ (I.outward.hi : ℝ) := by exact_mod_cast hb.2.2.1
  exact ⟨hl.trans h.1, h.2.trans hu⟩

theorem outward_width (I : Interval) (h : I.hi - I.lo ≤ 1/2) :
    I.outward.hi - I.outward.lo ≤ 1 := by
  have hb := outward_bounds I
  linarith [hb.2.1, hb.2.2.2]

/-- Rounding preserves arbitrary coverage, including coincident and nearby roots. -/
theorem outward_cover (xs : List Interval) (x : ℝ)
    (h : ∃ I ∈ xs, I.Contains x) :
    ∃ J ∈ xs.map Interval.outward, J.Contains x := by
  obtain ⟨I, hi, hx⟩ := h
  exact ⟨I.outward, List.mem_map.mpr ⟨I, hi, rfl⟩, outward_contains I x hx⟩

open Polynomial

def rats (p : List ℤ) : List ℚ := p.map Int.cast
noncomputable def realPoly (p : List ℤ) : Polynomial ℝ :=
  (ratListToPoly (rats p)).map (Rat.castHom ℝ)

def splitCover (p : List ℤ) (a b : ℚ) (n : ℕ) : List Interval :=
  if polyNoRootIcoBool (rats p) a b then [] else
    match n with
    | 0 => [⟨a,b⟩]
    | k+1 => splitCover p a ((a+b)/2) k ++ splitCover p ((a+b)/2) b k

theorem split_count (p : List ℤ) (n : ℕ) (a b : ℚ) (s : Finset ℝ)
    (hs : ∀ x ∈ Set.Ico (a : ℝ) b, (realPoly p).eval x = 0 → x ∈ s) :
    (splitCover p a b n).length ≤ s.card := by
  induction n generalizing a b s with
  | zero =>
    rw [splitCover]
    split
    · simp
    next h =>
      rw [polyNoRootIcoBool_eq_true_iff] at h
      push Not at h
      obtain ⟨x,hx,he⟩ := h
      exact Finset.card_pos.mpr ⟨x, hs x hx he⟩
  | succ n ih =>
    rw [splitCover]
    split
    · simp
    let m := (a+b)/2
    by_cases hab : a ≤ b
    · have ha : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show a ≤ m by unfold m; linarith)
      have hb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show m ≤ b by unfold m; linarith)
      rw [List.length_append, ← Finset.card_filter_add_card_filter_not (fun x => x < (m : ℝ))]
      exact Nat.add_le_add
        (ih a m _ fun x hx he => Finset.mem_filter.mpr
          ⟨hs x ⟨hx.1,hx.2.trans_le hb⟩ he,hx.2⟩)
        (ih m b _ fun x hx he => Finset.mem_filter.mpr
          ⟨hs x ⟨ha.trans hx.1,hx.2⟩ he,not_lt.mpr hx.1⟩)
    · rename_i h
      exact False.elim (h (by
        rw [polyNoRootIcoBool_eq_true_iff]
        intro x hx
        exact False.elim (hab (Rat.cast_le.mp (hx.1.trans hx.2.le)))))


theorem split_hits (p : List ℤ) (x : ℝ) (he : (realPoly p).eval x = 0)
    (n : ℕ) (a b : ℚ) (hx : x ∈ Set.Ico (a : ℝ) b) :
    ∃ I ∈ splitCover p a b n, I.Contains x := by
  induction n generalizing a b with
  | zero =>
    rw [splitCover, ite_eq_right (fun h => (polyNoRootIcoBool_eq_true_iff _ _ _).mp h x hx he)]
    exact ⟨_, List.mem_singleton_self _, hx.1, hx.2.le⟩
  | succ n ih =>
    rw [splitCover, ite_eq_right (fun h => (polyNoRootIcoBool_eq_true_iff _ _ _).mp h x hx he)]
    let m := (a+b)/2
    rcases lt_or_ge x (m : ℝ) with h|h
    · obtain ⟨I,hi,hc⟩ := ih a m ⟨hx.1,h⟩
      exact ⟨I,List.mem_append_left _ hi,hc⟩
    · obtain ⟨I,hi,hc⟩ := ih m b ⟨h,hx.2⟩
      exact ⟨I,List.mem_append_right _ hi,hc⟩

theorem split_width (p : List ℤ) (n : ℕ) (a b : ℚ) (ha : a ≤ b)
    (hb : b-a ≤ 2^n) (I : Interval) (hi : I ∈ splitCover p a b n) :
    I.lo ≤ I.hi ∧ I.hi - I.lo ≤ 1 := by
  induction n generalizing a b with
  | zero =>
    rw [splitCover] at hi
    split at hi
    · simp at hi
    simp only [List.mem_singleton] at hi
    subst I
    exact ⟨ha,by simpa using hb⟩
  | succ n ih =>
    rw [splitCover] at hi
    split at hi
    · simp at hi
    rw [pow_succ] at hb
    rcases List.mem_append.mp hi with h|h
    · exact ih a ((a+b)/2) (by linarith) (by linarith) h
    · exact ih ((a+b)/2) b (by linarith) (by linarith) h


def Fits (p : List ℤ) (t : ℕ) : Prop :=
  ∀ i : ℕ, (p[i]?.getD 0).natAbs ≤ 2^t

theorem real_coeff (p : List ℤ) (i : ℕ) :
    (realPoly p).coeff i = (p[i]?.getD 0 : ℤ) := by
  simp only [realPoly, coeff_map, coeff_ratListToPoly, rats, List.getElem?_map]
  cases p[i]? <;> simp

theorem radius (p : List ℤ) (t : ℕ) (hp : realPoly p ≠ 0) (ht : Fits p t)
    (x : ℝ) (he : (realPoly p).eval x = 0) : |x| < (2:ℝ)^t + 1 := by
  have h := IsRoot.norm_lt_cauchyBound hp (a := x) he
  have hl : 1 ≤ ‖(realPoly p).leadingCoeff‖₊ := by
    have hn := leadingCoeff_ne_zero.mpr hp
    rw [leadingCoeff, real_coeff] at hn ⊢
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    norm_cast at hn ⊢
    exact Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have hu : (realPoly p).cauchyBound ≤ (2 : NNReal)^t + 1 := by
    unfold cauchyBound
    apply add_le_add_left
    apply le_trans (div_le_self (by positivity) hl)
    apply Finset.sup_le
    intro i _
    rw [real_coeff, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    push_cast
    have hi := ht i
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  have hx := NNReal.coe_lt_coe.mpr (h.trans_le hu)
  simpa [Real.norm_eq_abs] using hx


def cover (p : List ℤ) (t : ℕ) : List Interval :=
  splitCover p (-(2^t+1)) (2^t+1) (t+2)

theorem cover_spec (p : List ℤ) (t d : ℕ) (hp : realPoly p ≠ 0)
    (hd : (realPoly p).natDegree ≤ d) (ht : Fits p t) :
    (cover p t).length ≤ d ∧
    (∀ I ∈ cover p t, I.lo ≤ I.hi ∧ I.hi - I.lo ≤ 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 → ∃ I ∈ cover p t, I.Contains x := by
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))
    exact split_count p _ _ _ _ fun x _ he =>
      Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
  · intro I hi
    apply split_width p (t+2) (-(2^t+1)) (2^t+1) _ _ I hi
    · linarith [show (0:ℚ) ≤ 2^t by positivity]
    · rw [pow_add]
      linarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := t)]
  · intro x he
    apply split_hits p x he
    have hx := abs_lt.mp (radius p t hp ht x he)
    simpa using hx.imp_left le_of_lt


/-- Signed numerator and positive denominator, in registers 0 and 1. -/
structure Fraction where
  a : ℤ
  b : ℤ
  pos : 0 < b

def Fraction.value (u : Fraction) : ℚ := u.a / u.b
def Fraction.bits (u : Fraction) := (intBits u.a).length + (intBits u.b).length
def Fraction.store (u : Fraction) : Cmd.Store
  | 0 => intBits u.a
  | 1 => intBits u.b
  | _ => []

structure FloorImpl where
  cmd : Cmd
  q : Fraction → ℤ
  correct : ∀ u, u.b * q u ≤ u.a ∧ u.a < u.b * (q u + 1)
  size : ∀ u, (intBits (q u)).length ≤ u.bits + 1
  cost : Cmd.Affordable cmd Fraction.bits (fun _ => 1) Fraction.store
    (fun u i => if i = 0 then intBits (q u) else [])

structure BinaryImpl (op : ℚ → ℚ → ℚ) where
  cmd : Cmd
  out : Fraction × Fraction → Fraction
  correct : ∀ z, (out z).value = op z.1.value z.2.value
  size : ∀ z, (out z).bits ≤ 2 * (z.1.bits + z.2.bits) + 4
  cost : Cmd.Affordable cmd (fun z : Fraction × Fraction => z.1.bits + z.2.bits)
    (fun _ => 1) (fun z i => if i < 2 then z.1.store i else z.2.store (i-2))
    (fun z => (out z).store)

structure Arithmetic where
  floor : FloorImpl
  add : BinaryImpl (· + ·)
  mul : BinaryImpl (· * ·)

/-- The integer output k encodes [k,k+1] for bX-a. -/
theorem linear_spec (F : FloorImpl) :
    Cmd.Affordable F.cmd Fraction.bits (fun _ => 1) Fraction.store
      (fun u i => if i = 0 then intBits (F.q u) else []) ∧
    ∀ u : Fraction, (intBits (F.q u)).length ≤ u.bits + 1 ∧
      ∀ x : ℝ, u.b * x - u.a = 0 → (F.q u : ℝ) ≤ x ∧ x < F.q u + 1 := by
  refine ⟨F.cost, fun u => ⟨F.size u, fun x hx => ?_⟩⟩
  have hb : (0:ℝ) < u.b := by exact_mod_cast u.pos
  have h := F.correct u
  have h₁ : (u.b : ℝ) * F.q u ≤ u.a := by exact_mod_cast h.1
  have h₂ : (u.a : ℝ) < u.b * (F.q u + 1 : ℝ) := by exact_mod_cast h.2
  exact ⟨le_of_mul_le_mul_left (by linarith) hb, lt_of_mul_lt_mul_left (by linarith) hb.le⟩


def tau : List ℤ → ℕ
  | [] => 0
  | z :: zs => max z.natAbs.size (tau zs)

theorem tau_fits (p : List ℤ) : Fits p (tau p) := by
  intro i
  induction p generalizing i with
  | nil => simp
  | cons z zs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, tau]
      exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    | succ i =>
      simp only [List.getElem?_cons_succ, tau]
      exact (ih i).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

def cell (k : ℤ) : Interval := ⟨k, k+1⟩

theorem grid (p : List ℤ) (n : ℕ) (k : ℤ) (I : Interval)
    (hi : I ∈ splitCover p k (k + (2:ℚ)^n) n) :
    ∃ j : ℤ, k ≤ j ∧ j+1 ≤ k + 2^n ∧ I = cell j := by
  induction n generalizing k with
  | zero =>
    rw [splitCover] at hi
    split at hi
    · simp at hi
    simp only [List.mem_singleton, pow_zero] at hi
    exact ⟨k,le_rfl,by simp,hi⟩
  | succ n ih =>
    rw [splitCover] at hi
    split at hi
    · simp at hi
    have hm : ((k:ℚ) + (k + 2^(n+1)))/2 = k + 2^n := by ring
    rw [hm, List.mem_append] at hi
    rw [pow_succ]
    rcases hi with h|h
    · obtain ⟨j,hl,hu,hj⟩ := ih k h
      exact ⟨j,hl,by linarith [show (0:ℤ) ≤ 2^n by positivity],hj⟩
    · obtain ⟨j,hl,hu,hj⟩ := ih (k+2^n) (by
        push_cast
        rw [show (k:ℚ) + 2^n + 2^n = k + 2^(n+1) by ring]
        exact h)
      exact ⟨j,by linarith [show (0:ℤ) ≤ 2^n by positivity],by linarith,hj⟩

def unitCover (p : List ℤ) : List Interval :=
  let r : ℚ := 2^(tau p + 1)
  splitCover p (-r) r (tau p + 2)

theorem unit_grid (p : List ℤ) (I : Interval) (hi : I ∈ unitCover p) :
    ∃ j : ℤ, I = cell j ∧ (intBits j).length ≤ tau p + 3 ∧
      (intBits (j+1)).length ≤ tau p + 3 := by
  obtain ⟨j,hl,hu,hj⟩ := grid p (tau p + 2) (-(2^(tau p + 1))) I (by
    push_cast
    rw [show -(2:ℚ)^(tau p+1) + 2^(tau p+2) = 2^(tau p+1) by ring]
    exact hi)
  rw [pow_succ _ (tau p + 1)] at hu
  have h : (2:ℤ)^(tau p+1) = ↑((2:ℕ)^(tau p+1)) := by norm_cast
  rw [h] at hl hu
  have hb (z : ℤ) (hz : z.natAbs ≤ 2^(tau p+1)) :
      (intBits z).length ≤ tau p + 3 := by
    have hs : z.natAbs.size ≤ tau p + 2 := Nat.size_le.mpr (by
      rw [pow_succ]
      have : 0 < (2:ℕ)^(tau p+1) := by positivity
      omega)
    rw [length_intBits]
    omega
  exact ⟨j,hj,hb _ (by omega),hb _ (by omega)⟩


theorem unit_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (unitCover p).length ≤ (realPoly p).natDegree ∧
    (∀ I ∈ unitCover p, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 → ∃ I ∈ unitCover p, I.Contains x := by
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
    exact split_count p _ _ _ _ fun x _ he =>
      Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
  · intro I hi
    obtain ⟨j,rfl,_⟩ := unit_grid p I hi
    simp [cell]
  · intro x he
    apply split_hits p x he
    have hx := abs_lt.mp (radius p _ hp (tau_fits p) x he)
    simp only [Set.mem_Ico]
    push_cast
    rw [pow_succ]
    have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := tau p)
    constructor <;> linarith

def newtonQ (u : Fraction) : ℤ := (Division.signedNewton u.a u.b.toNat).1

theorem newton_bounds (u : Fraction) :
    u.b * newtonQ u ≤ u.a ∧ u.a < u.b * (newtonQ u + 1) := by
  have hb := u.pos
  rw [newtonQ, Division.signedNewton_correct _ _ (by omega), Int.toNat_of_nonneg hb.le]
  exact Division.floor_bounds _ _ hb

theorem newton_length (u : Fraction) :
    (intBits (newtonQ u)).length ≤ (intBits u.a).length := by
  have h := (Division.signedNewton_size u.a u.b.toNat (by have := u.pos; omega)).1
  simp only [length_intBits, newtonQ]
  omega

def newtonFloor (cmd : Cmd)
    (run : Cmd.Affordable cmd Fraction.bits (fun _ => 1) Fraction.store
      (fun u i => if i = 0 then intBits (newtonQ u) else [])) : FloorImpl where
  cmd := cmd
  q := newtonQ
  correct := newton_bounds
  size u := by
    unfold Fraction.bits
    have := newton_length u
    omega
  cost := run


def signedCode : Code ℤ where
  enc j := Code.wrap (intBits j)
  prefix_free h := by
    obtain ⟨he,ht⟩ := Code.wrap_prefix h
    exact ⟨intBits_injective he, ht⟩

def indices (p : List ℤ) : List ℤ := (unitCover p).map (fun I => ⌊I.lo⌋)

theorem recover (p : List ℤ) : (indices p).map cell = unitCover p := by
  rw [indices, List.map_map]
  conv => rhs; rw [← List.map_id (unitCover p)]
  apply List.map_congr_left
  intro I hi
  obtain ⟨k,rfl,_⟩ := unit_grid p I hi
  simp [cell]

theorem signed_list_size (t : ℕ) (xs : List ℤ) (hs : ∀ j ∈ xs, (intBits j).length ≤ t + 3) :
    ((Code.list signedCode).enc xs).length ≤ xs.length * (2 * t + 8) + 1 := by
  induction xs with
  | nil => simp [Code.length_list]
  | cons j xs ih =>
    have hh := hs j (by simp)
    have ht := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    simp only [Code.length_list, List.map_cons, List.sum_cons, signedCode,
      Code.length_wrap, List.length_cons, Nat.succ_mul] at ht ⊢
    omega

theorem output_size (p : List ℤ) (hp : realPoly p ≠ 0) :
    ((Code.list signedCode).enc (indices p)).length ≤
      (realPoly p).natDegree * (2 * tau p + 8) + 1 := by
  apply le_trans (signed_list_size (tau p) (indices p) ?_)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by
      rw [indices, List.length_map]; exact (unit_spec p hp).1)) _
  · intro j hj
    obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k,rfl,hk,_⟩ := unit_grid p I hi
    simpa [cell] using hk


/-- The trace includes unsuccessful tests. Both subtrees are visited only
when the parent contains a root and the width still needs refinement. -/
def traced (p : List ℤ) (a b : ℚ) (n : ℕ) : List Interval × List Interval :=
  if polyNoRootIcoBool (rats p) a b then ([], [⟨a,b⟩]) else
    match n with
    | 0 => ([⟨a,b⟩], [⟨a,b⟩])
    | k+1 =>
      let l := traced p a ((a+b)/2) k
      let r := traced p ((a+b)/2) b k
      (l.1 ++ r.1, ⟨a,b⟩ :: (l.2 ++ r.2))

theorem traced_eq (p : List ℤ) (n : ℕ) (a b : ℚ) :
    (traced p a b n).1 = splitCover p a b n := by
  induction n generalizing a b with
  | zero => rw [traced, splitCover]; split <;> rfl
  | succ n ih =>
    rw [traced, splitCover]
    split
    · rfl
    · simp only [ih]

theorem trace_bound (p : List ℤ) (n : ℕ) (a b : ℚ) :
    (traced p a b n).2.length ≤ 1 + 2*n*(splitCover p a b n).length := by
  induction n generalizing a b with
  | zero => rw [traced]; split <;> simp
  | succ n ih =>
    rw [traced]
    split
    · simp
    next h =>
      have pos : 1 ≤ (splitCover p a b (n+1)).length := by
        have he := h
        rw [polyNoRootIcoBool_eq_true_iff] at he
        push Not at he
        obtain ⟨x,hx,hz⟩ := he
        obtain ⟨I,hi,_⟩ := split_hits p x hz (n+1) a b hx
        exact List.length_pos_of_mem hi
      rw [splitCover, ite_eq_right h] at pos ⊢
      simp only [List.length_cons, List.length_append] at pos ⊢
      linarith [ih a ((a+b)/2), ih ((a+b)/2) b]

def tests (p : List ℤ) : List Interval :=
  let r : ℚ := 2^(tau p+1)
  (traced p (-r) r (tau p+2)).2

theorem tests_count (p : List ℤ) (hp : realPoly p ≠ 0) :
    (tests p).length ≤ 1 + 2*(tau p+2)*(realPoly p).natDegree := by
  exact (trace_bound p (tau p+2) _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (unit_spec p hp).1) _)


theorem trace_grid (p : List ℤ) (n : ℕ) (a b : ℤ) (hab : b-a = 2^n)
    (I : Interval) (hi : I ∈ (traced p a b n).2) :
    ∃ u v : ℤ, a ≤ u ∧ u < v ∧ v ≤ b ∧ I = ⟨u,v⟩ := by
  induction n generalizing a b with
  | zero =>
    have h : I = ⟨a,b⟩ := by
      rw [traced] at hi
      split at hi <;> simpa using hi
    exact ⟨a,b,le_rfl,by linarith,le_rfl,h⟩
  | succ n ih =>
    rw [pow_succ] at hab
    have ht : 0 < (2:ℤ)^n := by positivity
    rw [traced] at hi
    split at hi
    · exact ⟨a,b,le_rfl,by omega,le_rfl,by simpa using hi⟩
    let m := a + 2^n
    have hm : ((a:ℚ)+b)/2 = m := by
      have he : a+b = 2*m := by unfold m; omega
      have eq : (a:ℚ)+b = 2*m := by exact_mod_cast he
      linarith
    rw [hm] at hi
    simp only [List.mem_cons, List.mem_append] at hi
    rcases hi with h|h|h
    · exact ⟨a,b,le_rfl,by omega,le_rfl,h⟩
    · obtain ⟨u,v,hu,hv,hw,he⟩ := ih a m (by unfold m; omega) h
      exact ⟨u,v,hu,hv,hw.trans (by unfold m; omega),he⟩
    · obtain ⟨u,v,hu,hv,hw,he⟩ := ih m b (by unfold m; omega) h
      exact ⟨u,v,le_trans (by unfold m; omega) hu,hv,hw,he⟩


theorem tests_size (p : List ℤ) (I : Interval) (hi : I ∈ tests p) :
    ∃ u v : ℤ, I = ⟨u,v⟩ ∧ u < v ∧ (intBits u).length ≤ tau p + 3 ∧
      (intBits v).length ≤ tau p + 3 := by
  let r : ℤ := 2^(tau p+1)
  obtain ⟨u,v,hl,hu,hv,he⟩ := trace_grid p (tau p+2) (-r) r
    (by unfold r; ring) I (by unfold r; push_cast; exact hi)
  have hr : r = ↑((2:ℕ)^(tau p+1)) := by unfold r; norm_cast
  rw [hr] at hl hv
  have hb (z : ℤ) (hz : z.natAbs ≤ 2^(tau p+1)) :
      (intBits z).length ≤ tau p + 3 := by
    have hs : z.natAbs.size ≤ tau p + 2 := Nat.size_le.mpr (by
      rw [pow_succ]
      have : 0 < (2:ℕ)^(tau p+1) := by positivity
      omega)
    rw [length_intBits]
    omega
  exact ⟨u,v,he,hu,hb _ (by omega),hb _ (by omega)⟩


/-- Count only splits with occupied cells on both sides. -/
def forks (p : List ℤ) (a b : ℚ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    if polyNoRootIcoBool (rats p) a b then 0 else
      let m := (a+b)/2
      forks p a m n + forks p m b n +
        (if (splitCover p a m n).isEmpty || (splitCover p m b n).isEmpty then 0 else 1)

theorem forks_eq (p : List ℤ) (a b : ℚ) (n : ℕ) :
    forks p a b n = (splitCover p a b n).length - 1 := by
  induction n generalizing a b with
  | zero => rw [forks,splitCover]; split <;> rfl
  | succ n ih =>
    rw [forks,splitCover]
    split
    · rfl
    simp only [ih,List.length_append]
    generalize splitCover p a ((a+b)/2) n = xs
    generalize splitCover p ((a+b)/2) b n = ys
    cases xs <;> cases ys <;> simp; omega

theorem unit_forks (p : List ℤ) (hp : realPoly p ≠ 0) :
    forks p (-(2^(tau p+1))) (2^(tau p+1)) (tau p+2) ≤ (realPoly p).natDegree - 1 := by
  rw [forks_eq]
  exact Nat.sub_le_sub_right (unit_spec p hp).1 1


theorem trace_nonempty (p : List ℤ) (a b : ℚ) (n : ℕ) :
    1 ≤ (traced p a b n).2.length := by
  cases n <;> rw [traced] <;> split <;> simp

theorem trace_lower (p : List ℤ) (x : ℝ) (he : (realPoly p).eval x = 0)
    (a b : ℚ) (n : ℕ) (hx : x ∈ Set.Ico (a : ℝ) b) :
    1 + 2*n ≤ (traced p a b n).2.length := by
  induction n generalizing a b with
  | zero => exact trace_nonempty p a b 0
  | succ n ih =>
    rw [traced, ite_eq_right (fun h => (polyNoRootIcoBool_eq_true_iff _ _ _).mp h x hx he)]
    simp only [List.length_cons,List.length_append]
    let m := (a+b)/2
    rcases lt_or_ge x (m : ℝ) with h|h
    · linarith [ih a m ⟨hx.1,h⟩,trace_nonempty p m b n]
    · linarith [ih m b ⟨h,hx.2⟩,trace_nonempty p a m n]

theorem tests_lower (p : List ℤ) (hp : realPoly p ≠ 0)
    (hr : ∃ x : ℝ, (realPoly p).eval x = 0) :
    1 + 2*(tau p + 2) ≤ (tests p).length := by
  obtain ⟨x,he⟩ := hr
  apply trace_lower p x he
  have hx := abs_lt.mp (radius p _ hp (tau_fits p) x he)
  simp only [Set.mem_Ico]
  push_cast
  rw [pow_succ]
  have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := tau p)
  constructor <;> linarith


/-- With integral numerator bounds one unit apart, division by a positive
integer places the entire closed range in a single integer cell. -/
theorem quotient_cell (u : Fraction) (x : ℝ)
    (hl : (u.a : ℝ) ≤ u.b * x) (hu : (u.b : ℝ) * x ≤ u.a + 1) :
    (cell (newtonQ u)).Contains x := by
  obtain ⟨h₁,h₂⟩ := newton_bounds u
  have h₃ : u.a + 1 ≤ u.b * (newtonQ u + 1) := by omega
  have hb : (0:ℝ) < u.b := by exact_mod_cast u.pos
  simp only [cell,Interval.Contains]
  push_cast
  exact ⟨le_of_mul_le_mul_left (le_trans (by exact_mod_cast h₁) hl) hb,
    le_of_mul_le_mul_left (hu.trans (by exact_mod_cast h₃)) hb⟩

def disc (a b c : ℤ) := b^2 - 4*a*c

/-- Freeze once the iterate reaches the lower integer square root. -/
def sqrtIter (n : ℕ) : ℕ → ℕ
  | 0 => 2^((n.size+1)/2)
  | k+1 =>
    let x := sqrtIter n k
    if x*x ≤ n then x else (x + n/x)/2

theorem sqrt_start (n : ℕ) (hn : 0 < n) :
    n < (sqrtIter n 0)^2 ∧ (sqrtIter n 0)^2 ≤ 4*n := by
  rw [sqrtIter, ← pow_mul]
  constructor
  · exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · have hs := Nat.size_pos.mpr hn
    have h : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
    calc
      _ ≤ 2^((n.size-1)+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 4*n := by rw [pow_add]; omega

theorem sqrt_step (n x : ℕ) (h : n < x*x) :
    n.sqrt ≤ (x+n/x)/2 ∧ (x+n/x)/2 ≤ x := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have hu : n/x < x := (Nat.div_lt_iff_lt_mul hx).mpr h
  have hl : 2*n.sqrt ≤ x+n/x := by
    by_cases he : 2*n.sqrt ≤ x
    · exact he.trans (Nat.le_add_right _ _)
    have : 2*n.sqrt-x ≤ n/x := by
      rw [Nat.le_div_iff_mul_le hx, Nat.sub_mul, Nat.sub_le_iff_le_add]
      nlinarith [Nat.sqrt_le n, Nat.pow_two (n.sqrt-x), Nat.pow_two (x-n.sqrt)]
    omega
  omega

theorem sqrt_range (n k : ℕ) (hn : 0 < n) :
    n.sqrt ≤ sqrtIter n k ∧ sqrtIter n k ≤ sqrtIter n 0 := by
  induction k with
  | zero =>
    exact ⟨(Nat.sqrt_lt'.mpr (sqrt_start n hn).1).le,le_rfl⟩
  | succ k ih =>
    rw [sqrtIter.eq_2]
    split
    · exact ih
    next h =>
      have hs := sqrt_step n _ (lt_of_not_ge h)
      exact ⟨hs.1,hs.2.trans ih.2⟩


theorem sqrt_contract (x y r D : ℕ) (hr : 0 < r)
    (hx : r ≤ x) (hy : 2*y*x ≤ x*x+r*r) (he : D*x ≤ D*r+2*r) :
    D^2*y ≤ D^2*r+2*r := by
  have hsq : (D*x)^2 + (D*r)^2 ≤ 2*(D*x)*(D*r)+(2*r)^2 := by
    have hl := Nat.mul_le_mul_left D hx
    have h₁ : 0 ≤ (D*x : ℤ) - D*r := sub_nonneg.mpr (by exact_mod_cast hl)
    have h₂ : (D*x : ℤ) - D*r ≤ 2*r := sub_le_iff_le_add'.mpr (by exact_mod_cast he)
    have h₃ := pow_le_pow_left₀ h₁ h₂ 2
    zify
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < 2*x by omega)
  nlinarith [Nat.mul_le_mul_left (D^2) hy, Nat.mul_le_mul_left (4*r) hx]

theorem sqrt_error (n k : ℕ) (hn : 0 < n) :
    let r := n.sqrt+1
    let D := 2^(2^k)
    D*sqrtIter n k ≤ D*r+2*r := by
  dsimp only
  induction k with
  | zero =>
    have h : sqrtIter n 0 ≤ 2*(n.sqrt+1) := by
      nlinarith [(sqrt_start n hn).2, Nat.lt_succ_sqrt' n]
    norm_num
    omega
  | succ k ih =>
    rw [pow_succ, pow_mul, sqrtIter]
    split
    next h =>
      have hx := Nat.le_sqrt.mpr h
      exact (Nat.mul_le_mul_left _ (hx.trans (Nat.le_succ _))).trans (Nat.le_add_right _ _)
    next h =>
      let x := sqrtIter n k
      have hx : n.sqrt+1 ≤ x := Nat.sqrt_lt.mpr (lt_of_not_ge h)
      apply sqrt_contract x _ _ _ (by omega) hx _ ih
      have hh : 2*((x+n/x)/2) ≤ x+n/x := by omega
      nlinarith [Nat.mul_le_mul_right x hh, Nat.div_mul_le_self n x, Nat.lt_succ_sqrt n]


def fastSqrt (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let x := sqrtIter n (n.size+2).size
    if x*x ≤ n then x else x-1

theorem fastSqrt_eq (n : ℕ) : fastSqrt n = n.sqrt := by
  unfold fastSqrt
  split
  · subst n; decide
  next hn =>
    have hp : 0 < n := by omega
    let k := (n.size+2).size
    let D := 2^(2^k)
    have hd : 2*(n.sqrt+1) < D := by
      have hh : 2^(n.size+2) ≤ D := Nat.pow_le_pow_right (by decide)
        (Nat.lt_size_self (n.size+2)).le
      rw [pow_add] at hh
      have := Nat.lt_size_self n
      have := Nat.sqrt_le_self n
      omega
    have he : D*sqrtIter n k ≤ D*(n.sqrt+1)+2*(n.sqrt+1) := sqrt_error n k hp
    have hu : sqrtIter n k < n.sqrt+2 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
      rw [show n.sqrt+2 = (n.sqrt+1)+1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    have hl := (sqrt_range n k hp).1
    change (if sqrtIter n k * sqrtIter n k ≤ n then sqrtIter n k else sqrtIter n k - 1) = _
    split
    next h => exact le_antisymm (Nat.le_sqrt.mpr h) hl
    next h =>
      have := Nat.sqrt_lt.mpr (lt_of_not_ge h)
      omega


def quadraticIndices (a b c : ℤ) : List ℤ :=
  let D := disc a b c
  let B := if a < 0 then -b else b
  if h : 0 < 2*|a| then
    if D < 0 then [] else
      let s : ℤ := fastSqrt D.toNat
      let r := newtonQ ⟨s-B,2*|a|,h⟩
      if D = 0 then [r] else [newtonQ ⟨-s-1-B,2*|a|,h⟩,r]
  else []

theorem sqrt_window (D : ℤ) (z : ℝ) (he : z^2 = D) :
    let s : ℝ := D.toNat.sqrt
    s ≤ |z| ∧ |z| < s + 1 := by
  have hd : 0 ≤ D := by exact_mod_cast (he ▸ sq_nonneg z : (0:ℝ) ≤ D)
  have hz : |z|^2 = (D.toNat : ℝ) := by
    rw [sq_abs,he]
    exact_mod_cast (Int.toNat_of_nonneg hd).symm
  have hl : (D.toNat.sqrt : ℝ)^2 ≤ D.toNat := by exact_mod_cast Nat.sqrt_le' D.toNat
  have hu : (D.toNat : ℝ) < ((D.toNat.sqrt : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' D.toNat
  dsimp
  constructor <;> nlinarith [abs_nonneg z, Nat.cast_nonneg (α := ℝ) D.toNat.sqrt]

theorem quadratic_hits (a b c : ℤ) (ha : a ≠ 0) (x : ℝ)
    (hx : (a:ℝ)*x^2 + b*x + c = 0) :
    ∃ j ∈ quadraticIndices a b c, (cell j).Contains x := by
  let B := if a < 0 then -b else b
  let d := 2*|a|
  let z : ℝ := d*x+B
  have hd : 0 < d := mul_pos (by decide) (abs_pos.mpr ha)
  have he : z^2 = (disc a b c : ℝ) := by
    unfold z d B disc
    rcases lt_or_ge a 0 with h|h
    · rw [abs_of_neg h, ite_eq_left h]
      push_cast
      linear_combination 4*(a:ℝ)*hx
    · rw [abs_of_nonneg h, ite_eq_right (not_lt.mpr h)]
      push_cast
      linear_combination 4*(a:ℝ)*hx
  have hn : 0 ≤ disc a b c := by exact_mod_cast (he ▸ sq_nonneg z : (0:ℝ) ≤ disc a b c)
  let s : ℤ := (disc a b c).toNat.sqrt
  have hw : (s:ℝ) ≤ |z| ∧ |z| < s+1 := by
    simpa [s] using sqrt_window _ z he
  unfold quadraticIndices
  dsimp only
  rw [dite_eq_left hd, ite_eq_right (not_lt.mpr hn), fastSqrt_eq]
  rcases le_or_gt 0 z with h|h
  · rw [abs_of_nonneg h] at hw
    refine ⟨newtonQ ⟨s-B,d,hd⟩, ?_, quotient_cell _ _ ?_ ?_⟩
    · split <;> simp [s,B,d]
    all_goals dsimp only; push_cast; unfold z at hw; linarith
  · have hnz : disc a b c ≠ 0 := by
      intro hz
      rw [hz,Int.cast_zero] at he
      nlinarith
    rw [abs_of_neg h] at hw
    rw [ite_eq_right hnz]
    refine ⟨newtonQ ⟨-s-1-B,d,hd⟩, List.mem_cons_self, quotient_cell _ _ ?_ ?_⟩
    all_goals dsimp only; push_cast; unfold z at hw; linarith



theorem quadratic_count (a b c : ℤ) : (quadraticIndices a b c).length ≤ 2 := by
  unfold quadraticIndices
  dsimp only
  split
  · split
    · decide
    · split <;> simp
  · decide

def hybrid (p : List ℤ) : List Interval :=
  match p with
  | [c,b,a] => if a = 0 then unitCover p else (quadraticIndices a b c).map cell
  | _ => unitCover p

theorem hybrid_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (hybrid p).length ≤ (realPoly p).natDegree ∧
    (∀ I ∈ hybrid p, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 → ∃ I ∈ hybrid p, I.Contains x := by
  unfold hybrid
  split
  · rename_i c b a
    split
    · exact unit_spec _ hp
    next ha =>
      refine ⟨?_,?_,?_⟩
      · rw [List.length_map]
        apply (quadratic_count _ _ _).trans
        apply le_natDegree_of_ne_zero
        simp [real_coeff,ha]
      · intro I hi
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        simp [cell]
      · intro x he
        have hx : (a:ℝ)*x^2 + b*x + c = 0 := by
          simp [realPoly,rats,ratListToPoly] at he
          linarith
        obtain ⟨j,hj,hh⟩ := quadratic_hits a b c ha x hx
        exact ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,hh⟩
  · exact unit_spec _ hp


/-- Charge one division even on frozen rounds. For n > 0 every divisor is positive. -/
def sqrtArg (n k : ℕ) : Fraction :=
  ⟨n, ↑(max 1 (sqrtIter n k)), by omega⟩

theorem sqrt_positive (n k : ℕ) (hn : 0 < n) : 1 ≤ sqrtIter n k :=
  (Nat.le_sqrt.mpr (show 1*1 ≤ n by omega)).trans (sqrt_range n k hn).1

theorem sqrt_quotient (F : FloorImpl) (n k : ℕ) (hn : 0 < n) :
    F.q (sqrtArg n k) = ↑(n / sqrtIter n k) := by
  let u := sqrtArg n k
  obtain ⟨hl,hu⟩ := F.correct u
  have he := Division.quotient_unique u.a u.b (F.q u) (u.a-u.b*F.q u) u.pos
    (by ring) (by linarith) (by linarith)
  have h := congrArg Prod.fst he.symm
  simpa [Division.divRem,u,sqrtArg,max_eq_right (sqrt_positive n k hn)] using h

theorem sqrt_arg_size (n k : ℕ) (hn : 0 < n) :
    (sqrtArg n k).bits ≤ 2*(n.size+2)+6 := by
  have hs := (sqrt_range n k hn).2
  rw [sqrtIter] at hs
  have ht : (sqrtIter n k).size ≤ n.size+1 := Nat.size_le.mpr (by
    apply hs.trans_lt
    exact pow_lt_pow_right₀ (by decide) (by have := Nat.size_pos.mpr hn; omega))
  simp only [Fraction.bits,sqrtArg,max_eq_right (sqrt_positive n k hn),
    length_intBits,Int.natAbs_natCast]
  omega


theorem sqrt_div_cost (F : FloorImpl) :
    ∃ (T : Fraction → ℕ) (B : Budget),
      (∀ u, Cmd.Runs F.cmd u.store (T u)
        (fun i => if i = 0 then intBits (F.q u) else [])) ∧
      ∀ n : ℕ, 0 < n →
        ((List.range (n.size+2).size).map (fun k => (T (sqrtArg n k) : ℝ))).sum ≤
          B.soft (2*(n.size+2)+6) := by
  obtain ⟨T,cost,runs⟩ := Cmd.affordable_iff.mp F.cost
  obtain ⟨B,bound⟩ := cost.to_soft (by
    intro u
    simp only [Fraction.bits,length_intBits]
    omega)
  let c := 3/Real.log 2+5
  have hc : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  refine ⟨T,⟨c*B.factor,mul_pos hc B.positive,B.degree+1⟩,runs,?_⟩
  intro n hn
  let l := n.size+2
  let m := 2*l+6
  have ht (k : ℕ) (_ : k ∈ List.range l.size) :
      (T (sqrtArg n k):ℝ) ≤ B.soft m :=
    (bound _).trans (B.soft_mono (sqrt_arg_size n k hn))
  have hh : (l.size:ℝ) ≤ c*Real.log (2+m) := by
    apply le_trans _ (Division.rounds_log l)
    linarith [Nat.cast_nonneg (α := ℝ) l.size]
  calc
    _ ≤ ((List.range l.size).map (fun _ => B.soft m)).sum := List.sum_le_sum ht
    _ = (l.size:ℝ)*B.soft m := by simp [List.map_const']
    _ ≤ (c*Real.log (2+m))*B.soft m :=
      mul_le_mul_of_nonneg_right hh (B.soft_nonneg m)
    _ = _ := by simp only [Budget.soft, pow_succ, m, l]; ring


theorem coeff_bounds (a b c : ℤ) :
    let R := 2^tau [c,b,a]
    a.natAbs ≤ R ∧ b.natAbs ≤ R ∧ c.natAbs ≤ R := by
  exact ⟨tau_fits [c,b,a] 2,tau_fits [c,b,a] 1,tau_fits [c,b,a] 0⟩

theorem disc_bound (a b c : ℤ) :
    (disc a b c).natAbs ≤ 5*(2^tau [c,b,a])^2 := by
  obtain ⟨ha,hb,hc⟩ := coeff_bounds a b c
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul]
  change b.natAbs^2 + 4*a.natAbs*c.natAbs ≤ _
  calc
    _ ≤ (2^tau [c,b,a])^2 + 4*(2^tau [c,b,a])*2^tau [c,b,a] := by gcongr
    _ = _ := by ring

theorem disc_size (a b c : ℤ) :
    (disc a b c).toNat.size ≤ 2*tau [c,b,a]+3 := by
  apply Nat.size_le.mpr
  rw [pow_add,mul_comm 2 (tau _),pow_mul]
  have h := disc_bound a b c
  have hp : 0 < ((2:ℕ)^tau [c,b,a])^2 := by positivity
  omega

theorem radical_bound (a b c : ℤ) :
    fastSqrt (disc a b c).toNat < 3*2^tau [c,b,a] := by
  rw [fastSqrt_eq,Nat.sqrt_lt',mul_pow]
  have h := disc_bound a b c
  have hp : 0 < ((2:ℕ)^tau [c,b,a])^2 := by positivity
  omega

theorem quadratic_size (a b c j : ℤ) (hj : j ∈ quadraticIndices a b c) :
    (intBits j).length ≤ tau [c,b,a]+4 := by
  let t := tau [c,b,a]
  have hb := (coeff_bounds a b c).2.1
  have hs := radical_bound a b c
  have hp : 0 < (2:ℕ)^tau [c,b,a] := by positivity
  have aux (u : Fraction) (h : u.a.natAbs ≤ 4*2^t) :
      (intBits (newtonQ u)).length ≤ t+4 := by
    apply (newton_length u).trans
    have hu : u.a.natAbs.size ≤ t+3 := Nat.size_le.mpr (by
      rw [pow_add]
      have : 0 < (2:ℕ)^t := by positivity
      omega)
    rw [length_intBits]
    omega
  unfold quadraticIndices at hj
  dsimp only at hj
  split at hj
  · split at hj
    · simp at hj
    · split at hj <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      · subst j
        apply aux
        dsimp [t]
        split <;> omega
      · rcases hj with rfl|rfl <;> apply aux <;> dsimp [t] <;> split <;> omega
  · simp at hj


def hybridIndices (p : List ℤ) : List ℤ :=
  match p with
  | [c,b,a] => if a = 0 then indices p else quadraticIndices a b c
  | _ => indices p

theorem hybrid_recover (p : List ℤ) : (hybridIndices p).map cell = hybrid p := by
  unfold hybridIndices hybrid
  split
  · split
    · exact recover _
    · rfl
  · exact recover _

theorem hybrid_output_size (p : List ℤ) (hp : realPoly p ≠ 0) :
    ((Code.list signedCode).enc (hybridIndices p)).length ≤
      (realPoly p).natDegree * (2*tau p+10) + 1 := by
  have hc := (hybrid_spec p hp).1
  rw [← hybrid_recover,List.length_map] at hc
  have hi (q : List ℤ) (j : ℤ) (hj : j ∈ indices q) :
      (intBits j).length ≤ tau q+4 := by
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k,rfl,hk,_⟩ := unit_grid q I hI
    simpa [cell] using (show (intBits k).length ≤ tau q+4 by omega)
  have hs (j : ℤ) (hj : j ∈ hybridIndices p) :
      (intBits j).length ≤ tau p+1+3 := by
    rw [show tau p+1+3 = tau p+4 by omega]
    unfold hybridIndices at hj
    split at hj
    · split at hj
      · exact hi _ _ hj
      · exact quadratic_size _ _ _ _ hj
    · exact hi _ _ hj
  apply (signed_list_size (tau p+1) _ hs).trans
  rw [show 2*(tau p+1)+8 = 2*tau p+10 by omega]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _


def squareArg (n k : ℕ) : ℤ × ℤ := (sqrtIter n k,sqrtIter n k)

theorem square_size (n k : ℕ) (hn : 0 < n) :
    Division.argLength (squareArg n k) ≤ 2*(n.size+2)+6 := by
  have hs := (sqrt_range n k hn).2
  rw [sqrtIter] at hs
  have ht : (sqrtIter n k).size ≤ n.size+1 := Nat.size_le.mpr (by
    apply hs.trans_lt
    exact pow_lt_pow_right₀ (by decide) (by have := Nat.size_pos.mpr hn; omega))
  simp only [Division.argLength,squareArg,length_intBits,Int.natAbs_natCast]
  omega

/-- Include the final square used by the one-step correction. -/
theorem sqrt_square_cost (M : Division.FastMultiply) :
    ∃ (T : ℤ × ℤ → ℕ) (B : Budget),
      (∀ p, Cmd.Runs M.cleanProgram (Division.operands p) (T p) (Division.resultStore p)) ∧
      ∀ n : ℕ, 0 < n →
        ((List.range ((n.size+2).size+1)).map (fun k => (T (squareArg n k) : ℝ))).sum ≤
          B.soft (2*(n.size+2)+6) := by
  obtain ⟨T,cost,runs⟩ := Cmd.affordable_iff.mp M.clean_affordable
  obtain ⟨B,bound⟩ := cost.to_soft (by
    intro p
    simp only [Division.argLength,length_intBits]
    omega)
  let c := 3/Real.log 2+5
  have hc : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  refine ⟨T,⟨c*B.factor,mul_pos hc B.positive,B.degree+1⟩,runs,?_⟩
  intro n hn
  let l := n.size+2
  let m := 2*l+6
  have ht (k : ℕ) (_ : k ∈ List.range (l.size+1)) :
      (T (squareArg n k):ℝ) ≤ B.soft m :=
    (bound _).trans (B.soft_mono (square_size n k hn))
  have hh : (l.size:ℝ)+1 ≤ c*Real.log (2+m) := by
    apply le_trans _ (Division.rounds_log l)
    linarith [Nat.cast_nonneg (α := ℝ) l.size]
  calc
    _ ≤ ((List.range (l.size+1)).map (fun _ => B.soft m)).sum := List.sum_le_sum ht
    _ = ((l.size:ℝ)+1)*B.soft m := by simp [List.map_const']
    _ ≤ (c*Real.log (2+m))*B.soft m :=
      mul_le_mul_of_nonneg_right hh (B.soft_nonneg m)
    _ = _ := by simp only [Budget.soft, pow_succ, m, l]; ring

theorem halve_runs (σ : Cmd.Store) (a : ℕ) (ha : σ 0 = intBits a)
    (hc : (σ 1).length = 1) :
    Cmd.Runs (Division.shiftCmd 0 1) σ 8
      (Function.update (Function.update σ 1 []) 0 (intBits (↑(a/2 : ℕ)))) := by
  simpa [hc] using Division.shift_runs 0 1 (by decide) σ a ha

def sqrtCharges (T : Fraction → ℕ) (U : ℤ × ℤ → ℕ) (n : ℕ) : ℝ :=
  ((List.range (n.size+2).size).map (fun k => (T (sqrtArg n k) : ℝ))).sum +
  ((List.range ((n.size+2).size+1)).map (fun k => (U (squareArg n k) : ℝ))).sum +
  (↑((n.size+2).size*8 : ℕ) : ℝ)


/-- Isolated machine executions, excluding transfer between calls. -/
theorem quadratic_sqrt_cost (F : FloorImpl) (M : Division.FastMultiply) :
    ∃ (T : Fraction → ℕ) (U : ℤ × ℤ → ℕ) (B : Budget),
      (∀ u, Cmd.Runs F.cmd u.store (T u)
        (fun i => if i = 0 then intBits (F.q u) else [])) ∧
      (∀ p, Cmd.Runs M.cleanProgram (Division.operands p) (U p) (Division.resultStore p)) ∧
      ∀ a b c : ℤ, 0 < disc a b c →
        sqrtCharges T U (disc a b c).toNat ≤ B.soft (4*tau [c,b,a]+16) := by
  obtain ⟨T,D,hr,hd⟩ := sqrt_div_cost F
  obtain ⟨U,S,hs,hu⟩ := sqrt_square_cost M
  obtain ⟨H,hh⟩ := Division.shift_total
  refine ⟨T,U,(D.join S).join H,hr,hs,?_⟩
  intro a b c h
  let n := (disc a b c).toNat
  have hn : 0 < n := by unfold n; omega
  let l := n.size+2
  have ht : (↑(l.size*8 : ℕ) : ℝ) ≤ H.soft (2*l+6) := by
    apply le_trans _ (hh l)
    have hl : 8 ≤ 12*l+7 := by unfold l; omega
    exact_mod_cast Nat.mul_le_mul (Nat.le_succ l.size) hl
  have hm : 2*l+6 ≤ 4*tau [c,b,a]+16 := by
    unfold l n
    have := disc_size a b c
    omega
  exact ((add_le_add ((add_le_add (hd n hn) (hu n hn)).trans
    (D.soft_add_le S _)) ht).trans ((D.join S).soft_add_le H _)).trans
      (((D.join S).join H).soft_mono hm)


/-- Remove repeated factors over the rationals, in increasing coefficient order. -/
def simplePart (p : List ℚ) : List ℚ :=
  polyTrim (polyDivMod p (polyGcd p (polyDeriv p))).1

theorem simplePart_eq (p : List ℚ) :
    ratListToPoly (simplePart p) =
      ratListToPoly p / gcd (ratListToPoly p) (ratListToPoly p).derivative := by
  rw [simplePart,ratListToPoly_polyTrim,ratListToPoly_polyDivMod_fst,
    ratListToPoly_polyGcd,ratListToPoly_polyDeriv]

/-- Product of denominators and the scaled coefficients, without a gcd reduction. -/
def integralize : List ℚ → ℕ × List ℤ
  | [] => (1,[])
  | q :: qs =>
    let t := integralize qs
    (q.den*t.1, q.num*t.1 :: t.2.map (fun z => (q.den : ℤ)*z))

theorem integralize_pos (p : List ℚ) : 0 < (integralize p).1 := by
  induction p with
  | nil => decide
  | cons q qs ih => exact Nat.mul_pos q.den_pos ih

theorem scale_real (p : List ℤ) (k : ℤ) :
    realPoly (p.map (fun z => k*z)) = C (k:ℝ) * realPoly p := by
  ext i
  rw [real_coeff,coeff_C_mul,real_coeff,List.getElem?_map]
  cases p[i]? <;> simp

theorem real_cons (a : ℤ) (p : List ℤ) :
    realPoly (a::p) = C (a:ℝ) + X * realPoly p := by
  simp [realPoly,rats]

theorem integralize_eq (p : List ℚ) :
    realPoly (integralize p).2 =
      C ((integralize p).1 : ℝ) * (ratListToPoly p).map (Rat.castHom ℝ) := by
  induction p with
  | nil => simp [integralize, realPoly, rats]
  | cons q qs ih =>
    have hq : (q.num : ℝ) = (q.den : ℝ) * q := by
      rw [Rat.cast_def]
      have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      field_simp
    simp only [integralize,real_cons,scale_real,ih,ratListToPoly_cons,
      Polynomial.map_add,Polynomial.map_mul,map_C,map_X,Rat.coe_castHom,
      Nat.cast_mul,Int.cast_mul,Int.cast_natCast,hq,map_mul]
    ring

def reduced (p : List ℤ) := (integralize (simplePart (rats p))).2

theorem simple_factor (P : Polynomial ℚ) (hp : P ≠ 0) :
    gcd P P.derivative * (P / gcd P P.derivative) = P := by
  have hd := gcd_dvd_left P P.derivative
  exact EuclideanDomain.mul_div_cancel' (fun h => hp (zero_dvd_iff.mp (h ▸ hd))) hd


theorem simple_real (P : Polynomial ℚ) (hp : P ≠ 0) :
    let f := Rat.castHom ℝ
    let Q := (P / gcd P P.derivative).map f
    Q ≠ 0 ∧ Q.natDegree ≤ (P.map f).natDegree ∧
      ∀ x : ℝ, (Q.IsRoot x ↔ (P.map f).IsRoot x) ∧ Q.rootMultiplicity x ≤ 1 := by
  let f := Rat.castHom ℝ
  let d := gcd P P.derivative
  let Q := (P / d).map f
  have hP : P.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hp
  have he : d.map f * Q = P.map f := by
    unfold Q d
    rw [← Polynomial.map_mul,simple_factor P hp]
  have hm : d.map f * Q ≠ 0 := he.symm ▸ hP
  have hd := left_ne_zero_of_mul hm
  have hq := right_ne_zero_of_mul hm
  have hdiv : Q ∣ P.map f := ⟨d.map f,by rw [mul_comm,he]⟩
  refine ⟨hq,natDegree_le_of_dvd hdiv hP,?_⟩
  intro x
  have hder : d.map f ∣ (P.map f).derivative := by
    obtain ⟨w,hw⟩ := gcd_dvd_right P P.derivative
    exact ⟨w.map f,by rw [derivative_map,hw,Polynomial.map_mul]⟩
  constructor
  · refine ⟨fun h => (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr h).trans hdiv)),?_⟩
    apply isRoot_of_isRoot_of_dvd_derivative_mul hP
    exact (dvd_of_eq he.symm).trans (mul_dvd_mul_right hder Q)
  · change Q.rootMultiplicity x ≤ 1
    let m := (P.map f).rootMultiplicity x
    have hm' : m = (d.map f).rootMultiplicity x + Q.rootMultiplicity x := by
      rw [← rootMultiplicity_mul hm,he]
    let A := (X - C x)^(m-1)
    have h₁ : A ∣ P.map f :=
      (pow_dvd_pow _ (Nat.sub_le m 1)).trans (pow_rootMultiplicity_dvd _ _)
    have h₂ : A ∣ (P.map f).derivative := by
      by_cases hz : (P.map f).derivative = 0
      · rw [hz]; exact dvd_zero _
      exact (le_rootMultiplicity_iff hz).mp
        (rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _)
    have hg : A ∣ d.map f := by
      have h : EuclideanDomain.gcd P P.derivative ∣ d :=
        dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨w,hw⟩ := h
      rw [hw,EuclideanDomain.gcd_eq_gcd_ab,Polynomial.map_mul,Polynomial.map_add,
        Polynomial.map_mul,Polynomial.map_mul,← derivative_map]
      exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left h₁ _)
        (dvd_mul_of_dvd_left h₂ _)) _
    have hl : m-1 ≤ (d.map f).rootMultiplicity x := (le_rootMultiplicity_iff hd).mpr hg
    omega


theorem reduced_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    realPoly (reduced p) ≠ 0 ∧
    (realPoly (reduced p)).natDegree ≤ (realPoly p).natDegree ∧
    ∀ x : ℝ, ((realPoly (reduced p)).eval x = 0 ↔ (realPoly p).eval x = 0) ∧
      (realPoly (reduced p)).rootMultiplicity x ≤ 1 := by
  have hP : ratListToPoly (rats p) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Rat.castHom ℝ).injective).mp hp
  obtain ⟨hq,hd,hr⟩ := simple_real _ hP
  have hc : ((integralize (simplePart (rats p))).1 : ℝ) ≠ 0 := by
    exact_mod_cast (integralize_pos (simplePart (rats p))).ne'
  rw [reduced,integralize_eq,simplePart_eq]
  refine ⟨mul_ne_zero (C_ne_zero.mpr hc) hq,?_,?_⟩
  · rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)]
    exact hd
  · intro x
    rw [rootMultiplicity_C_mul hc,eval_mul,eval_C,mul_eq_zero,or_iff_right hc]
    exact hr x

theorem reduced_degree_drop (p : List ℤ) (hp : realPoly p ≠ 0)
    (x : ℝ) (hx : 1 < (realPoly p).rootMultiplicity x) :
    (realPoly (reduced p)).natDegree < (realPoly p).natDegree := by
  have hP : ratListToPoly (rats p) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Rat.castHom ℝ).injective).mp hp
  let P := ratListToPoly (rats p)
  let f := Rat.castHom ℝ
  let d := (gcd P P.derivative).map f
  let Q := (P / gcd P P.derivative).map f
  have he : d * Q = realPoly p := by
    unfold d Q
    rw [← Polynomial.map_mul,simple_factor _ hP]
    rfl
  have hm := he.symm ▸ hp
  have hh : (d*Q).rootMultiplicity x > 1 := he.symm ▸ hx
  rw [rootMultiplicity_mul hm] at hh
  have hq : Q.rootMultiplicity x ≤ 1 := ((simple_real _ hP).2.2 x).2
  have hpos : 0 < d.natDegree := lt_of_lt_of_le (show 0 < d.rootMultiplicity x by omega)
    (by simpa using natDegree_le_of_dvd (pow_rootMultiplicity_dvd d x) (left_ne_zero_of_mul hm))
  rw [reduced,integralize_eq,simplePart_eq,← he,natDegree_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)]
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_C]
  exact Nat.add_lt_add_right hpos _



def dispatch (p : List ℤ) : List ℤ :=
  match p with
  | [c,b] =>
    if h : b < 0 then [newtonQ ⟨c,-b,by omega⟩]
    else if h : 0 < b then [newtonQ ⟨-c,b,h⟩] else []
  | [_] => []
  | _ => hybridIndices p

theorem dispatch_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (dispatch p).length ≤ (realPoly p).natDegree ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ j ∈ dispatch p, (cell j).Contains x := by
  unfold dispatch
  split
  · rename_i c b
    have hd (h : b ≠ 0) : 1 ≤ (realPoly [c,b]).natDegree := by
      apply le_natDegree_of_ne_zero
      simp [real_coeff,h]
    constructor
    · split
      · exact hd (by omega)
      · split
        · exact hd (by omega)
        · simp
    · intro x hx
      simp [realPoly,rats,ratListToPoly] at hx
      split
      · refine ⟨_,List.mem_singleton_self _,quotient_cell _ _ ?_ ?_⟩ <;>
          dsimp <;> push_cast <;> linarith
      · split
        · refine ⟨_,List.mem_singleton_self _,quotient_cell _ _ ?_ ?_⟩ <;>
            dsimp <;> push_cast <;> linarith
        · have hb : b = 0 := by omega
          subst b
          simp at hx
          subst c
          simp [realPoly,rats,ratListToPoly] at hp
  · rename_i c
    simp [realPoly,rats,ratListToPoly] at hp ⊢
    exact hp
  · obtain ⟨hc,_,hh⟩ := hybrid_spec _ hp
    rw [← hybrid_recover,List.length_map] at hc
    refine ⟨hc,fun x hx => ?_⟩
    obtain ⟨I,hi,he⟩ := hh x hx
    rw [← hybrid_recover] at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,hj,he⟩

def preparedIndices (p : List ℤ) := dispatch (reduced p)

theorem prepared_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (preparedIndices p).length ≤ (realPoly p).natDegree ∧
    (∀ I ∈ (preparedIndices p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (preparedIndices p).map cell, I.Contains x := by
  obtain ⟨hn,hd,hr⟩ := reduced_spec p hp
  obtain ⟨hc,hh⟩ := dispatch_spec _ hn
  refine ⟨hc.trans hd,?_,?_⟩
  · intro I hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp [cell]
  · intro x hx
    obtain ⟨j,hj,he⟩ := hh x ((hr x).1.mpr hx)
    exact ⟨cell j,List.mem_map.mpr ⟨j,hj,rfl⟩,he⟩


/-- Use the original coefficient length for serialization, even if clearing
denominators increased the intermediate coefficient length. -/
def boundedIndices (p : List ℤ) :=
  (preparedIndices p).filter (fun j => decide ((intBits j).length ≤ tau p+3))

theorem containing_size (p : List ℤ) (hp : realPoly p ≠ 0)
    (x : ℝ) (hx : (realPoly p).eval x = 0) (j : ℤ) (hj : (cell j).Contains x) :
    (intBits j).length ≤ tau p+3 := by
  have h := abs_lt.mp (radius p _ hp (tau_fits p) x hx)
  simp only [cell,Interval.Contains] at hj
  push_cast at hj
  have hl : -(2^(tau p):ℤ)-2 < j := by
    exact_mod_cast (show -(2^(tau p):ℝ)-2 < j by linarith)
  have hu : j < (2^(tau p):ℤ)+1 := by
    exact_mod_cast (show (j:ℝ) < (2^(tau p):ℝ)+1 by linarith)
  have he : (2:ℤ)^tau p = ↑((2:ℕ)^tau p) := by norm_cast
  rw [he] at hl hu
  have hs : j.natAbs.size ≤ tau p+2 := Nat.size_le.mpr (by
    rw [pow_add]
    have : 0 < (2:ℕ)^tau p := by positivity
    omega)
  rw [length_intBits]
  omega

theorem bounded_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (boundedIndices p).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (boundedIndices p)).length ≤
      (realPoly p).natDegree * (2*tau p+8)+1 ∧
    (∀ I ∈ (boundedIndices p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (boundedIndices p).map cell, I.Contains x := by
  obtain ⟨hc,hw,hh⟩ := prepared_spec p hp
  have hl : (boundedIndices p).length ≤ (realPoly p).natDegree :=
    (List.length_filter_le _ _).trans hc
  refine ⟨hl,?_,?_,?_⟩
  · exact (signed_list_size (tau p) _ (fun _ hj =>
      of_decide_eq_true (List.mem_filter.mp hj).2)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
  · intro I hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact hw _ (List.mem_map.mpr ⟨j,(List.mem_filter.mp hj).1,rfl⟩)
  · intro x hx
    obtain ⟨I,hi,he⟩ := hh x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨hj,decide_eq_true (containing_size p hp x hx j he)⟩,rfl⟩,he⟩


namespace Height

def Small (t : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^t ∧ q.den ≤ 2^t
def FitsQ (t : ℕ) (p : List ℚ) : Prop := ∀ q ∈ p, Small t q

variable {t u : ℕ} {a b : ℚ} {p q : List ℚ}

theorem Small.mono (ha : Small t a) (h : t ≤ u) : Small u a :=
  ⟨ha.1.trans (Nat.pow_le_pow_right (by decide) h),
   ha.2.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem FitsQ.mono (hp : FitsQ t p) (h : t ≤ u) : FitsQ u p :=
  fun x hx => (hp x hx).mono h

theorem zero (t : ℕ) : Small t 0 := by
  simpa [Small] using (one_le_pow₀ (show (1:ℕ) ≤ 2 by decide) (n := t))

theorem fraction (x y : ℤ) (hx : x.natAbs ≤ 2^t) (hy : y.natAbs ≤ 2^t) :
    Small t (Rat.divInt x y) := by
  by_cases h : y = 0
  · subst y; simpa using zero t
  constructor
  · by_cases hz : x = 0
    · subst x; simp
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd x h))).trans hx
  · have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd x y)
    rw [Int.natAbs_natCast] at hd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd).trans hy

theorem times (ha : Small t a) (hb : Small t b) : Small (2*t) (ratMul a b) := by
  rw [ratMul,Rat.mkRat_eq_divInt,mul_comm 2 t]
  apply fraction
  · rw [Int.natAbs_mul,pow_mul,sq]; exact Nat.mul_le_mul ha.1 hb.1
  · rw [Int.natAbs_natCast,pow_mul,sq]; exact Nat.mul_le_mul ha.2 hb.2

theorem divide (ha : Small t a) (hb : Small t b) : Small (2*t) (ratDiv a b) := by
  rw [ratDiv,mul_comm 2 t]
  apply fraction
  · rw [Int.natAbs_mul,Int.natAbs_natCast,pow_mul,sq]; exact Nat.mul_le_mul ha.1 hb.2
  · rw [Int.natAbs_mul,Int.natAbs_natCast,pow_mul,sq]; exact Nat.mul_le_mul ha.2 hb.1

theorem plus (ha : Small t a) (hb : Small t b) : Small (2*t+1) (ratAdd a b) := by
  rw [ratAdd,Rat.mkRat_eq_divInt,mul_comm 2 t]
  apply fraction
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      pow_succ,pow_mul,sq,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul hb.1 ha.2)
  · rw [Int.natAbs_natCast,pow_succ,pow_mul,sq]
    exact (Nat.mul_le_mul ha.2 hb.2).trans (by omega)

theorem trim (p : List ℚ) : (polyTrim p).Sublist p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [polyTrim]
    split
    · split
      · simp
      · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ ih


theorem FitsQ.trimmed (hp : FitsQ t p) : FitsQ t (polyTrim p) :=
  fun x hx => hp x ((trim p).subset hx)

theorem FitsQ.last (hp : FitsQ t p) : Small t (p.getLastD 0) := by
  cases p with
  | nil => exact zero t
  | cons a l => exact hp _ (List.getLast_mem _)

theorem sum (hp : FitsQ t p) (hq : FitsQ t q) : FitsQ (2*t+1) (polyAdd p q) := by
  induction p generalizing q with
  | nil => exact hq.mono (by omega)
  | cons a p ih =>
    cases q with
    | nil => exact hp.mono (by omega)
    | cons b q =>
      intro x hx
      rw [polyAdd,List.mem_cons] at hx
      rcases hx with rfl|h
      · exact plus (hp _ (by simp)) (hq _ (by simp))
      exact ih (fun y hy => hp y (by simp [hy])) (fun y hy => hq y (by simp [hy])) x h

theorem neg (hp : FitsQ t p) : FitsQ t (polyNeg p) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simpa [Small] using hp y hy

theorem pad (n : ℕ) (hp : FitsQ t p) : FitsQ t (List.replicate n 0 ++ p) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · rw [(List.mem_replicate.mp h).2]; exact zero t
  exact hp x h

theorem add_length (p q : List ℚ) : (polyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q => simp [polyAdd,ih]

theorem long (q : List ℚ) (b : ℚ) (k : ℕ) (acc r : List ℚ)
    (hq : FitsQ t q) (hb : Small t b) (ha : FitsQ t acc) (hr : FitsQ t r)
    (ht : 0 < t) :
    let z := polyDivMod.go q b k acc r
    FitsQ (9^k*t) z.1 ∧ FitsQ (9^k*t) z.2 ∧ z.2.length ≤ r.length := by
  induction k generalizing t acc r with
  | zero =>
    simp only [polyDivMod.go,pow_zero,one_mul]
    exact ⟨ha.trimmed,hr.trimmed,(trim r).length_le⟩
  | succ k ih =>
    rw [polyDivMod.go]
    dsimp only
    split
    · have h : t ≤ 9^(k+1)*t := Nat.le_mul_of_pos_left _ (by positivity)
      exact ⟨ha.trimmed.mono h,hr.trimmed.mono h,(trim r).length_le⟩
    next h =>
      let s := (polyTrim r).length - q.length
      let c := ratDiv ((polyTrim r).getLastD 0) b
      have hc : Small (2*t) c := divide hr.trimmed.last hb
      have h₁ : FitsQ (4*t) (List.replicate s 0 ++ [c]) := by
        apply pad
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact hc.mono (by omega)
      have h₂ : FitsQ (4*t) (List.replicate s 0 ++ q.map (ratMul c)) := by
        apply pad
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact (times hc ((hq y hy).mono (by omega))).mono (by omega)
      have hu := (sum (ha.mono (by omega)) h₁).mono (show 2*(4*t)+1 ≤ 9*t by omega)
      have hv := (sum (hr.trimmed.mono (by omega)) (neg h₂)).trimmed.mono
        (show 2*(4*t)+1 ≤ 9*t by omega)
      obtain ⟨hA,hR,hl⟩ := ih _ _ (hq.mono (by omega)) (hb.mono (by omega)) hu hv (by omega)
      rw [pow_succ,mul_assoc]
      refine ⟨hA,hR,hl.trans ((trim _).length_le.trans ?_)⟩
      simp only [add_length,polyNeg,List.length_map,List.length_append,List.length_replicate,s]
      have := (trim r).length_le
      omega


theorem division (hp : FitsQ t p) (hq : FitsQ t q) (ht : 0 < t)
    {d : ℕ} (hd : p.length ≤ d) :
    FitsQ (9^d*t) (polyDivMod p q).1 ∧ FitsQ (9^d*t) (polyDivMod p q).2 ∧
      (polyDivMod p q).2.length ≤ p.length := by
  have hl := (trim p).length_le
  have h := long (polyTrim q) _ (polyTrim p).length [] (polyTrim p)
    hq.trimmed hq.trimmed.last (by simp [FitsQ]) hp.trimmed ht
  have hm : 9^(polyTrim p).length*t ≤ 9^d*t :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hl.trans hd))
  unfold polyDivMod
  dsimp only
  cases he : polyTrim q with
  | nil => exact ⟨by simp [FitsQ],hp.trimmed.mono (Nat.le_mul_of_pos_left _ (by positivity)),hl⟩
  | cons a l =>
    rw [he] at h
    exact ⟨h.1.mono hm,h.2.1.mono hm,h.2.2.trans hl⟩

theorem euclid (d k : ℕ) (hp : FitsQ t p) (hq : FitsQ t q)
    (hl : p.length ≤ d) (hr : q.length ≤ d) (ht : 0 < t) :
    FitsQ ((9^d)^k*t) (polyGcd.go k p q) := by
  induction k generalizing t p q with
  | zero => simpa [polyGcd.go] using hp.trimmed
  | succ k ih =>
    have h := division hp.trimmed hq.trimmed ht ((trim p).length_le.trans hl)
    have hm := hq.trimmed.mono (show t ≤ 9^d*t from Nat.le_mul_of_pos_left _ (by positivity))
    have hh := ih hm h.2.1 ((trim q).length_le.trans hr)
      (h.2.2.trans ((trim p).length_le.trans hl)) (by positivity)
    rw [polyGcd.go,pow_succ,mul_assoc]
    cases he : polyTrim q with
    | nil => exact hp.trimmed.mono ((Nat.le_mul_of_pos_left t (show 0 < 9^d by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    | cons a l => rw [he] at hh; exact hh

theorem gcd_size {d : ℕ} (hp : FitsQ t p) (hq : FitsQ t q)
    (hl : p.length ≤ d) (hr : q.length ≤ d) (ht : 0 < t) :
    FitsQ (2*((9^d)^(d+1)*t)) (polyGcd p q) := by
  have hq' := (trim q).length_le.trans hr
  have h := (euclid d ((polyTrim q).length+1) hp.trimmed hq.trimmed
    ((trim p).length_le.trans hl) hq' ht).trimmed
  have hh := h.mono (Nat.mul_le_mul_right t
    (Nat.pow_le_pow_right (show 0 < 9^d by positivity) (Nat.succ_le_succ hq')))
  intro x hx
  unfold polyGcd at hx
  dsimp only at hx
  split at hx
  · simp at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact divide (hh y hy) hh.last

theorem deriv_size (hp : FitsQ t p) (hl : p.length ≤ 2^t) :
    FitsQ (2*t) (polyDeriv p) := by
  cases p with
  | nil => simp [polyDeriv,FitsQ]
  | cons a l =>
    unfold FitsQ polyDeriv
    rw [List.forall_mem_map,List.forall_mem_iff_getElem]
    intro i hi
    rw [List.getElem_zipIdx]
    rw [List.length_zipIdx] at hi
    apply times _ (hp _ (List.mem_cons_of_mem _ (List.getElem_mem hi)))
    change Small t ((↑(1+i) : ℤ) : ℚ)
    simp only [Small,Rat.num_intCast,Rat.den_intCast,Int.natAbs_natCast]
    simp only [List.length_cons] at hl
    exact ⟨by omega,by omega⟩


theorem cleared (hp : FitsQ t p) :
    (integralize p).1 ≤ 2^(t*p.length) ∧
    ∀ z ∈ (integralize p).2, z.natAbs ≤ 2^(t*p.length) := by
  induction p with
  | nil => simp [integralize]
  | cons a p ih =>
    obtain ⟨hd,hz⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    obtain ⟨ha,hb⟩ := hp a (by simp)
    simp only [integralize,List.length_cons,Nat.mul_succ,add_comm (t*p.length) t,pow_add]
    refine ⟨Nat.mul_le_mul hb hd,?_⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · rw [Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_le_mul ha hd
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hb (hz y hy)

theorem tau_le (xs : List ℤ) (h : ∀ z ∈ xs, z.natAbs ≤ 2^t) : tau xs ≤ t+1 := by
  induction xs with
  | nil => simp [tau]
  | cons z xs ih =>
    rw [tau]
    apply max_le _ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := h z (by simp)
    have : 0 < (2:ℕ)^t := by positivity
    omega

theorem last_nonzero (p : List ℚ) (h : polyTrim p ≠ []) :
    (polyTrim p)[(polyTrim p).length-1]?.getD 0 ≠ 0 := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    rw [polyTrim] at h ⊢
    cases he : polyTrim p with
    | nil =>
      rw [he] at h
      by_cases ha : a = 0
      · simp [ha] at h
      · simp [ha]
    | cons b l =>
      have hv := ih (by rw [he]; simp)
      rw [he] at hv
      simpa using hv

theorem simple_length (p : List ℚ) :
    (simplePart p).length ≤ p.length := by
  by_cases hz : simplePart p = []
  · simp [hz]
  have hn := last_nonzero _ hz
  change (simplePart p)[(simplePart p).length-1]?.getD 0 ≠ 0 at hn
  rw [← coeff_ratListToPoly] at hn
  have hd := le_natDegree_of_ne_zero hn
  rw [simplePart_eq] at hd
  have hP : ratListToPoly p ≠ 0 := by
    intro h
    rw [simplePart_eq,h,EuclideanDomain.zero_div,coeff_zero] at hn
    contradiction
  have hu := hd.trans (natDegree_le_of_dvd
    ⟨_,(simple_factor _ hP).symm.trans (mul_comm _ _)⟩ hP)
  have hl : (ratListToPoly p).natDegree ≤ p.length - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_ratListToPoly,List.getElem?_eq_none (by omega)]
    rfl
  cases p with
  | nil => exact False.elim (hP (by simp))
  | cons a p => simp only [List.length_cons] at hl ⊢; omega


theorem input (xs : List ℤ) : FitsQ (tau xs) (rats xs) := by
  induction xs with
  | nil => simp [rats,FitsQ]
  | cons z xs ih =>
    intro q hq
    rw [tau]
    rcases List.mem_cons.mp hq with rfl|h
    · simp only [Small,Rat.num_intCast,Rat.den_intCast]
      exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
        (le_max_left _ _)),by exact Nat.one_le_pow _ _ (by decide)⟩
    exact ih.mono (le_max_right _ _) _ h

def growth (d : ℕ) := 9^d * (2*((9^d)^(d+1)*2))

theorem simple_size (xs : List ℤ) (d : ℕ) (hd : xs.length ≤ d) :
    FitsQ (growth d * (tau xs+d+1)) (simplePart (rats xs)) := by
  let t := tau xs+d+1
  have ht : 0 < t := by unfold t; omega
  have hl : (rats xs).length ≤ d := by simpa [rats] using hd
  have hp := (input xs).mono (show tau xs ≤ t by unfold t; omega)
  have hr : (polyDeriv (rats xs)).length ≤ d := by
    cases he : rats xs with
    | nil => simp [polyDeriv]
    | cons a l => rw [he] at hl; simp [polyDeriv]; simp at hl; omega
  have hb := deriv_size hp (hl.trans ((show d ≤ t by unfold t; omega).trans
    (Nat.lt_two_pow_self).le))
  have hg := gcd_size (hp.mono (by omega)) hb hl hr (by omega)
  have hm : t ≤ 2*((9^d)^(d+1)*(2*t)) := by
    have : 2*t ≤ (9^d)^(d+1)*(2*t) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hx := (division (hp.mono hm) hg (ht.trans_le hm) hl).1.trimmed
  simpa only [growth,mul_assoc,t,simplePart] using hx

theorem reduced_size (xs : List ℤ) (d : ℕ) (hd : xs.length ≤ d) :
    tau (reduced xs) ≤ growth d * (tau xs+d+1) * d + 1 := by
  have hl := (simple_length (rats xs)).trans (show (rats xs).length ≤ d by simpa [rats] using hd)
  exact (tau_le _ (cleared (simple_size xs d hd)).2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)


def compact (xs : List ℤ) : List ℤ := (polyTrim (rats xs)).map Rat.num

theorem compact_sublist (xs : List ℤ) : (compact xs).Sublist xs := by
  simpa [compact,rats,Function.comp_def] using (trim (rats xs)).map Rat.num

theorem compact_eq (xs : List ℤ) : realPoly (compact xs) = realPoly xs := by
  have he : rats (compact xs) = polyTrim (rats xs) := by
    unfold compact
    change List.map _ (List.map _ _) = _
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (polyTrim (rats xs))]
    apply List.map_congr_left
    intro q hq
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ((trim (rats xs)).subset hq)
    simp
  rw [realPoly,he,ratListToPoly_polyTrim]
  rfl

theorem compact_length (xs : List ℤ) :
    (compact xs).length ≤ (realPoly xs).natDegree+1 := by
  rw [compact,List.length_map]
  by_cases hz : polyTrim (rats xs) = []
  · simp [hz]
  have hn := last_nonzero _ hz
  rw [← coeff_ratListToPoly,ratListToPoly_polyTrim] at hn
  have hd := le_natDegree_of_ne_zero hn
  rw [realPoly,natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
  omega

theorem tau_sublist {xs ys : List ℤ} (h : xs.Sublist ys) : tau xs ≤ tau ys := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)
  | cons_cons _ _ ih => exact max_le_max le_rfl ih

theorem compact_size (xs : List ℤ) (d : ℕ) (hd : (realPoly xs).natDegree ≤ d) :
    tau (reduced (compact xs)) ≤ growth (d+1) * (tau xs+(d+1)+1) * (d+1) + 1 := by
  apply (reduced_size _ (d+1) ((compact_length xs).trans (Nat.succ_le_succ hd))).trans
  have h := tau_sublist (compact_sublist xs)
  gcongr

end Height

def compactIndices (xs : List ℤ) := boundedIndices (Height.compact xs)

theorem compact_spec (xs : List ℤ) (hp : realPoly xs ≠ 0) :
    (compactIndices xs).length ≤ (realPoly xs).natDegree ∧
    ((Code.list signedCode).enc (compactIndices xs)).length ≤
      (realPoly xs).natDegree * (2*tau xs+8)+1 ∧
    (∀ I ∈ (compactIndices xs).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly xs).eval x = 0 →
      ∃ I ∈ (compactIndices xs).map cell, I.Contains x := by
  have h := bounded_spec (Height.compact xs) (by rwa [Height.compact_eq])
  rw [Height.compact_eq] at h
  refine ⟨h.1,h.2.1.trans ?_,h.2.2⟩
  have ht := Height.tau_sublist (Height.compact_sublist xs)
  gcongr


namespace Cluster

/-- Mean of all complex roots counted with multiplicity, computed from coefficients. -/
def center (p : List ℤ) : ℚ :=
  let q := Height.compact p
  let n := q.length-1
  (-((q[n-1]?.getD 0 : ℤ) : ℚ)) / (((q[n]?.getD 0 : ℤ) : ℚ) * n)

def start (p : List ℤ) : ℤ := ⌊center p⌋ - 1

theorem degree_eq (p : List ℤ) (hp : realPoly p ≠ 0) :
    (Height.compact p).length = (realPoly p).natDegree+1 := by
  apply le_antisymm (Height.compact_length p)
  by_contra! h
  have hz := leadingCoeff_ne_zero.mpr hp
  apply hz
  rw [leadingCoeff]
  have he := real_coeff (Height.compact p) (realPoly p).natDegree
  rw [Height.compact_eq,List.getElem?_eq_none (by omega)] at he
  simpa using he

theorem center_eq (p : List ℤ) (hp : realPoly p ≠ 0)
    (hd : 0 < (realPoly p).natDegree) (hs : (realPoly p).Splits) :
    (center p : ℝ) = (realPoly p).roots.sum / (realPoly p).natDegree := by
  have hc (i : ℕ) := real_coeff (Height.compact p) i
  simp only [Height.compact_eq] at hc
  unfold center
  simp only [degree_eq p hp,Nat.add_sub_cancel]
  push_cast
  rw [← hc,← hc,← nextCoeff_of_natDegree_pos hd,← leadingCoeff,
    hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
  have hl := leadingCoeff_ne_zero.mpr hp
  have hn : ((realPoly p).natDegree : ℝ) ≠ 0 := by positivity
  field_simp

theorem sum_bounds (s : Multiset ℝ) (x : ℝ)
    (h : ∀ y ∈ s, |x-y| ≤ 1) :
    (s.card:ℝ)*(x-1) ≤ s.sum ∧ s.sum ≤ (s.card:ℝ)*(x+1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := abs_le.mp (h a (by simp))
    have hb := ih (fun y hy => h y (by simp [hy]))
    rw [Multiset.card_cons,Multiset.sum_cons]
    push_cast
    constructor <;> linarith

def Close (p : List ℤ) : Prop :=
  ∀ x y : ℝ, (realPoly p).eval x = 0 → (realPoly p).eval y = 0 → |x-y| ≤ 1

theorem near (p : List ℤ) (hp : realPoly p ≠ 0) (hs : (realPoly p).Splits)
    (hc : Close p) (x : ℝ) (hx : (realPoly p).eval x = 0) :
    x ∈ Set.Ico (start p : ℝ) ((start p : ℝ)+4) := by
  have hd : 0 < (realPoly p).natDegree := by
    rw [hs.natDegree_eq_card_roots]
    exact Multiset.card_pos.mpr (fun h => by have hm := (mem_roots hp).mpr (show (realPoly p).IsRoot x from hx); simp [h] at hm)
  have hb := sum_bounds (realPoly p).roots x
    (fun y hy => hc x y hx ((mem_roots hp).mp hy))
  rw [← hs.natDegree_eq_card_roots] at hb
  have hn : (0:ℝ) < (realPoly p).natDegree := by positivity
  have hl : x-1 ≤ (center p:ℝ) := by
    rw [center_eq p hp hd hs, le_div_iff₀ hn,mul_comm]
    exact hb.1
  have hu : (center p:ℝ) ≤ x+1 := by
    rw [center_eq p hp hd hs,div_le_iff₀ hn,mul_comm]
    exact hb.2
  have hf : (⌊center p⌋:ℝ) ≤ (center p:ℝ) := by exact_mod_cast Int.floor_le (center p)
  have hg : (center p:ℝ) < (⌊center p⌋:ℝ)+1 := by
    exact_mod_cast Int.lt_floor_add_one (center p)
  simp only [Set.mem_Ico,start,Int.cast_sub,Int.cast_one]
  constructor <;> linarith


def accepts (p : List ℤ) : Bool :=
  let R : ℚ := 2^tau p+1
  let k : ℚ := start p
  polyNoRootIcoBool (rats p) (-R) k && polyNoRootIcoBool (rats p) (k+4) R

theorem accepts_iff (p : List ℤ) (hp : realPoly p ≠ 0) :
    accepts p = true ↔ ∀ x : ℝ, (realPoly p).eval x = 0 →
      x ∈ Set.Ico (start p : ℝ) ((start p : ℝ)+4) := by
  simp only [accepts,Bool.and_eq_true,polyNoRootIcoBool_eq_true_iff,Set.mem_Ico]
  push_cast
  constructor
  · rintro ⟨hl,hr⟩ x hx
    have hb := abs_lt.mp (radius p _ hp (tau_fits p) x hx)
    exact ⟨le_of_not_gt fun h => hl x ⟨hb.1.le,h⟩ hx,
      lt_of_not_ge fun h => hr x ⟨h,hb.2⟩ hx⟩
  · intro h
    exact ⟨fun x hx he => (not_lt.mpr (h x he).1) hx.2,
      fun x hx he => (not_lt.mpr hx.1) (h x he).2⟩

def localCover (p : List ℤ) : List Interval :=
  splitCover p (start p) (start p+4) 2

def localIndices (p : List ℤ) : List ℤ :=
  (localCover p).map (fun I => ⌊I.lo⌋)

theorem local_grid (p : List ℤ) (I : Interval) (hi : I ∈ localCover p) :
    ∃ j : ℤ, I = cell j := by
  obtain ⟨j,_,_,hj⟩ := grid p 2 (start p) I (by norm_num; exact hi)
  exact ⟨j,hj⟩

theorem local_recover (p : List ℤ) : (localIndices p).map cell = localCover p := by
  rw [localIndices,List.map_map]
  conv => rhs; rw [← List.map_id (localCover p)]
  apply List.map_congr_left
  intro I hi
  obtain ⟨j,rfl⟩ := local_grid p I hi
  simp [cell]


def solve (p : List ℤ) : List ℤ :=
  if accepts p then
    (localIndices p).filter (fun j => decide ((intBits j).length ≤ tau p+3))
  else compactIndices p

theorem solve_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (solve p).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (solve p)).length ≤
      (realPoly p).natDegree * (2*tau p+8)+1 ∧
    (∀ I ∈ (solve p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (solve p).map cell, I.Contains x := by
  by_cases ha : accepts p = true
  · have hc : (localCover p).length ≤ (realPoly p).natDegree := by
      apply le_trans _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
      exact split_count p _ _ _ _ fun x _ he =>
        Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
    have hl : (solve p).length ≤ (realPoly p).natDegree := by
      rw [solve,ite_eq_left ha]
      apply (List.length_filter_le _ _).trans
      rwa [localIndices,List.length_map]
    refine ⟨hl,?_,?_,?_⟩
    · apply (signed_list_size (tau p) _ ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
      intro j hj
      rw [solve,ite_eq_left ha] at hj
      exact of_decide_eq_true (List.mem_filter.mp hj).2
    · intro I hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      simp [cell]
    · intro x hx
      have hh := (accepts_iff p hp).mp ha x hx
      have h : ∃ I ∈ localCover p, I.Contains x := by
        apply split_hits p x hx
        push_cast
        exact hh
      rw [← local_recover] at h
      obtain ⟨I,hi,he⟩ := h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      rw [solve,ite_eq_left ha]
      exact ⟨_,List.mem_map.mpr ⟨j,List.mem_filter.mpr
        ⟨hj,decide_eq_true (containing_size p hp x hx j he)⟩,rfl⟩,he⟩
  · rw [solve,ite_eq_right ha]
    exact compact_spec p hp


theorem trace_cap (p : List ℤ) (a b : ℚ) (n : ℕ) :
    (traced p a b n).2.length + 1 ≤ 2^(n+1) := by
  induction n generalizing a b with
  | zero => rw [traced]; split <;> simp
  | succ n ih =>
    rw [traced,pow_succ _ (n+1)]
    split
    · simp only [List.length_singleton]
      have : 0 < (2:ℕ)^(n+1) := by positivity
      omega
    · simp only [List.length_cons,List.length_append]
      have := ih a ((a+b)/2)
      have := ih ((a+b)/2) b
      omega

theorem close_path (p : List ℤ) (hp : realPoly p ≠ 0) (hs : (realPoly p).Splits)
    (hc : Close p) :
    accepts p = true ∧
    2 + (traced p (start p) (start p+4) 2).2.length ≤ 9 := by
  refine ⟨(accepts_iff p hp).mpr (near p hp hs hc),?_⟩
  have := trace_cap p (start p) (start p+4) 2
  norm_num at this
  omega

end Cluster

namespace Bridge

def pack (x : Fraction) : Division.Fraction := ⟨x.a,x.b.toNat,by have := x.pos; omega⟩
def unpack (x : Division.Fraction) : Fraction := ⟨x.num,x.den,by exact_mod_cast x.positive⟩

theorem pack_bits (x : Fraction) : (pack x).bits = x.bits := by
  simp [pack,Division.Fraction.bits,Fraction.bits,Int.toNat_of_nonneg x.pos.le]

theorem pack_value (x : Fraction) : (pack x).value = x.value := by
  unfold Division.Fraction.value Fraction.value pack; dsimp only; rw [← Int.cast_natCast,Int.toNat_of_nonneg x.pos.le]

theorem unpack_value (x : Division.Fraction) : (unpack x).value = x.value := by
  simp [unpack,Division.Fraction.value,Fraction.value]

theorem unpack_store (x : Division.Fraction) : (unpack x).store = x.store := by
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

theorem pack_store (x : Fraction) : (pack x).store = x.store := by
  rw [← unpack_store]
  have he : unpack (pack x) = x := by
    cases x with
    | mk a b h => simp [pack,unpack,Int.toNat_of_nonneg h.le]
  rw [he]

def floor (M : Division.FastMultiply) : FloorImpl :=
  newtonFloor (Division.Fraction.roundClean M false) (by
    obtain ⟨a,B,h⟩ := Division.Fraction.round_affordable M false
    refine ⟨a,B,fun x => ?_⟩
    have he := h (pack x)
    rw [pack_bits,pack_store] at he
    dsimp only
    rw [newtonQ,Division.signedNewton_correct x.a x.b.toNat (pack x).positive]
    exact he)

def binary (op : ℚ → ℚ → ℚ) (f : Division.Fraction → Division.Fraction → Division.Fraction)
    (cmd : Cmd) (hc : ∀ x y, (f x y).value = op x.value y.value)
    (hs : ∀ x y, (f x y).bits ≤ 2*(x.bits+y.bits))
    (ht : Cmd.Affordable cmd Division.Fraction.pairLength (fun _ => 1)
      Division.Fraction.pairInput (fun p => (f p.1 p.2).store)) : BinaryImpl op where
  cmd := cmd
  out z := unpack (f (pack z.1) (pack z.2))
  correct z := by rw [unpack_value,hc,pack_value,pack_value]
  size z := by
    have h := hs (pack z.1) (pack z.2)
    rw [pack_bits,pack_bits] at h
    exact h.trans (Nat.le_add_right _ _)
  cost := by
    obtain ⟨a,B,h⟩ := ht
    refine ⟨a,B,fun z => ?_⟩
    have he := h (pack z.1,pack z.2)
    unfold Division.Fraction.pairInput Division.Fraction.pairLength at he
    simp only [pack_bits,pack_store] at he
    simp only [unpack_store]
    exact he

def arithmetic (M : Division.FastMultiply) : Arithmetic where
  floor := floor M
  add := binary _ Division.Fraction.add _ Division.Fraction.add_value
    (fun x y => (Division.Fraction.arithmetic_bits x y).1)
    (Division.Fraction.combine_affordable M false)
  mul := binary _ Division.Fraction.mul _ Division.Fraction.mul_value
    (fun x y => (Division.Fraction.arithmetic_bits x y).2.2.1)
    (Division.Fraction.mul_affordable M)

theorem sqrt_components (M : Division.FastMultiply) :
    ∃ (T : Fraction → ℕ) (U : ℤ × ℤ → ℕ) (B : Budget),
      (∀ u, Cmd.Runs (Division.Fraction.roundClean M false) u.store (T u)
        (fun i => if i = 0 then intBits (newtonQ u) else [])) ∧
      (∀ p, Cmd.Runs M.cleanProgram (Division.operands p) (U p) (Division.resultStore p)) ∧
      ∀ a b c : ℤ, 0 < disc a b c →
        sqrtCharges T U (disc a b c).toNat ≤ B.soft (4*tau [c,b,a]+16) :=
  quadratic_sqrt_cost (floor M) M

end Bridge


namespace TwoGroups

/-- Candidate windows only. Their validity is checked independently of the estimator. -/
def guess (p : List ℤ) : ℤ × ℤ :=
  let q := Height.compact p
  let n := q.length-1
  let a : ℚ := (q[n]?.getD 0 : ℤ)
  let b : ℚ := (q[n-1]?.getD 0 : ℤ)
  let c : ℚ := (q[n-2]?.getD 0 : ℤ)
  let m := Cluster.center p
  let v := ((b/a)^2 - 2*c/a)/n - m^2
  let s : ℤ := fastSqrt ⌊v⌋₊
  (⌊m⌋-s-1, ⌊m⌋+s-1)

def check (p : List ℤ) (a b : ℤ) : Bool :=
  let r : ℚ := 2^tau p + 1
  decide (a+4 ≤ b) && polyNoRootIcoBool (rats p) (-r) a &&
    polyNoRootIcoBool (rats p) (a+4) b && polyNoRootIcoBool (rats p) (b+4) r

def InWindow (a : ℤ) (x : ℝ) := x ∈ Set.Ico (a : ℝ) (a+4)

theorem check_iff (p : List ℤ) (hp : realPoly p ≠ 0) (a b : ℤ) :
    check p a b = true ↔ a+4 ≤ b ∧
      ∀ x : ℝ, (realPoly p).eval x = 0 → InWindow a x ∨ InWindow b x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,polyNoRootIcoBool_eq_true_iff,
    InWindow,Set.mem_Ico]
  push_cast
  constructor
  · rintro ⟨⟨⟨hab,hl⟩,hm⟩,hr⟩
    refine ⟨hab,fun x hx => ?_⟩
    have hb := abs_lt.mp (radius p _ hp (tau_fits p) x hx)
    have hu := le_of_not_gt (fun h => hl x ⟨hb.1.le,h⟩ hx)
    have hv := lt_of_not_ge (fun h => hr x ⟨h,hb.2⟩ hx)
    rcases lt_or_ge x (a+4 : ℝ) with h|h
    · exact Or.inl ⟨hu,h⟩
    exact Or.inr ⟨le_of_not_gt (fun h' => hm x ⟨h,h'⟩ hx),hv⟩
  · rintro ⟨hab,h⟩
    have he : (a:ℝ)+4 ≤ b := by exact_mod_cast hab
    refine ⟨⟨⟨hab,?_⟩,?_⟩,?_⟩
    all_goals
      intro x hx hz
      rcases h x hz with h'|h' <;> linarith

def window (p : List ℤ) (a : ℤ) := splitCover p a (a+4) 2
def pair (p : List ℤ) (a b : ℤ) := window p a ++ window p b


theorem pair_count (p : List ℤ) (hp : realPoly p ≠ 0) (a b : ℤ) (hab : a+4 ≤ b) :
    (pair p a b).length ≤ (realPoly p).natDegree := by
  let s := (realPoly p).roots.toFinset
  have hs (x : ℝ) (hx : (realPoly p).eval x = 0) : x ∈ s :=
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)
  have he : (a:ℝ)+4 ≤ b := by exact_mod_cast hab
  apply le_trans _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [pair,List.length_append,← Finset.card_filter_add_card_filter_not (fun x => x < (b:ℝ))]
  apply Nat.add_le_add
  · apply split_count
    intro x hx hz
    push_cast at hx
    exact Finset.mem_filter.mpr ⟨hs x hz,hx.2.trans_le he⟩
  · apply split_count
    intro x hx hz
    push_cast at hx
    exact Finset.mem_filter.mpr ⟨hs x hz,not_lt.mpr hx.1⟩

theorem window_grid (p : List ℤ) (a : ℤ) (I : Interval) (hi : I ∈ window p a) :
    ∃ j, I = cell j := by
  obtain ⟨j,_,_,hj⟩ := grid p 2 a I (by norm_num; exact hi)
  exact ⟨j,hj⟩

theorem pair_hits (p : List ℤ) (hp : realPoly p ≠ 0) (a b : ℤ) (h : check p a b = true)
    (x : ℝ) (hx : (realPoly p).eval x = 0) :
    ∃ j, cell j ∈ pair p a b ∧ (cell j).Contains x := by
  have hw (c : ℤ) (hc : InWindow c x) : ∃ j, cell j ∈ window p c ∧ (cell j).Contains x := by
    have hh : ∃ I ∈ window p c, I.Contains x := by
      apply split_hits p x hx
      push_cast
      exact hc
    obtain ⟨I,hi,he⟩ := hh
    obtain ⟨j,rfl⟩ := window_grid p c I hi
    exact ⟨j,hi,he⟩
  rcases ((check_iff p hp a b).mp h).2 x hx with hl|hr
  · obtain ⟨j,hj,he⟩ := hw a hl
    exact ⟨j,List.mem_append_left _ hj,he⟩
  · obtain ⟨j,hj,he⟩ := hw b hr
    exact ⟨j,List.mem_append_right _ hj,he⟩


def solveWith (p : List ℤ) (g : ℤ × ℤ) : List ℤ :=
  if check p g.1 g.2 then
    ((pair p g.1 g.2).map (fun I => ⌊I.lo⌋)).filter
      (fun j => decide ((intBits j).length ≤ tau p+3))
  else Cluster.solve p

theorem with_spec (p : List ℤ) (g : ℤ × ℤ) (hp : realPoly p ≠ 0) :
    (solveWith p g).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (solveWith p g)).length ≤
      (realPoly p).natDegree * (2*tau p+8)+1 ∧
    (∀ I ∈ (solveWith p g).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (solveWith p g).map cell, I.Contains x := by
  unfold solveWith
  split
  next h =>
    have hc := pair_count p hp _ _ ((check_iff p hp _ _).mp h).1
    have hl := (List.length_filter_le (fun j : ℤ => decide ((intBits j).length ≤ tau p+3))
      ((pair p g.1 g.2).map (fun I => ⌊I.lo⌋))).trans
        (by rw [List.length_map]; exact hc : _ ≤ (realPoly p).natDegree)
    refine ⟨hl,?_,?_,?_⟩
    · exact (signed_list_size (tau p) _ (fun _ hj =>
        of_decide_eq_true (List.mem_filter.mp hj).2)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
    · intro I hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      simp [cell]
    · intro x hx
      obtain ⟨j,hj,he⟩ := pair_hits p hp _ _ h x hx
      exact ⟨cell j,List.mem_map.mpr ⟨j,List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨cell j,hj,by simp [cell]⟩,
          decide_eq_true (containing_size p hp x hx j he)⟩,rfl⟩,he⟩
  · exact Cluster.solve_spec p hp

def solve (p : List ℤ) := solveWith p (guess p)

theorem solve_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (solve p).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (solve p)).length ≤
      (realPoly p).natDegree * (2*tau p+8)+1 ∧
    (∀ I ∈ (solve p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (solve p).map cell, I.Contains x :=
  with_spec p (guess p) hp

theorem test_cap (p : List ℤ) (a b : ℤ) :
    3 + (traced p a (a+4) 2).2.length + (traced p b (b+4) 2).2.length ≤ 17 := by
  have hl := Cluster.trace_cap p a (a+4) 2
  have hr := Cluster.trace_cap p b (b+4) 2
  norm_num at hl hr
  omega


/-- n times the sum of squares minus the square of the sum. -/
def spread (p : List ℤ) : ℚ :=
  let q := Height.compact p
  let n := q.length-1
  let a : ℚ := (q[n]?.getD 0 : ℤ)
  let b : ℚ := (q[n-1]?.getD 0 : ℤ)
  let c : ℚ := (q[n-2]?.getD 0 : ℤ)
  n * ((b/a)^2 - 2*c/a) - (b/a)^2

def squares (s : Multiset ℝ) : ℝ := (s.map (fun x => x^2)).sum

theorem squares_eq (s : Multiset ℝ) :
    squares s = s.sum^2 - 2*s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [squares, Multiset.esymm, Multiset.powersetCard_zero_right 1]
  | cons a s ih =>
    have h : (a ::ₘ s).esymm 2 = s.esymm 2 + a*s.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one]
      simpa using (Multiset.sum_map_mul_left (a := a) (s := s) (f := id))
    rw [h,Multiset.sum_cons]
    rw [squares,Multiset.map_cons,Multiset.sum_cons]
    change a^2 + squares s = _
    rw [ih]
    ring

theorem spread_eq (p : List ℤ) (hp : realPoly p ≠ 0) (hd : 2 ≤ (realPoly p).natDegree)
    (hs : (realPoly p).Splits) :
    (spread p : ℝ) = (realPoly p).natDegree * squares (realPoly p).roots -
      (realPoly p).roots.sum^2 := by
  have hc (i : ℕ) := real_coeff (Height.compact p) i
  simp only [Height.compact_eq] at hc
  have hv := coeff_eq_esymm_roots_of_splits hs (Nat.sub_le (realPoly p).natDegree 2)
  rw [show (realPoly p).natDegree - ((realPoly p).natDegree - 2) = 2 by omega] at hv
  simp only [spread, Cluster.degree_eq p hp, Nat.add_sub_cancel]
  push_cast
  rw [← hc,← hc,← hc,← nextCoeff_of_natDegree_pos (by omega), hv, ← leadingCoeff,
    hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, squares_eq]
  have hl := leadingCoeff_ne_zero.mpr hp
  field_simp

def weighted (p : List ℤ) (l r : ℕ) : ℤ × ℤ :=
  let s : ℚ := fastSqrt ⌊spread p / (l*r : ℚ)⌋₊
  let m := Cluster.center p
  (⌊m-s*r/(l+r : ℚ)⌋-1, ⌊m+s*l/(l+r : ℚ)⌋-1)

def align (g : ℤ × ℤ) : ℤ × ℤ := (g.1, max (g.1+4) g.2)

theorem align_hits (g : ℤ × ℤ) (x y : ℝ) (hxy : x ≤ y)
    (hx : InWindow g.1 x) (hy : InWindow g.2 y) :
    InWindow (align g).1 y ∨ InWindow (align g).2 y := by
  by_cases h : y < (g.1:ℝ)+4
  · exact Or.inl ⟨hx.1.trans hxy,h⟩
  right
  simp only [align,InWindow,Set.mem_Ico,Int.cast_max,Int.cast_add,Int.cast_ofNat]
  exact ⟨max_le (le_of_not_gt h) hy.1,hy.2.trans_le (by gcongr; exact le_max_right _ _)⟩

def options (p : List ℤ) : List (ℤ × ℤ) :=
  let n := (Height.compact p).length-1
  (List.range (n-1)).map (fun i => align (weighted p (i+1) (n-(i+1))))

theorem options_length (p : List ℤ) (hp : realPoly p ≠ 0) :
    (options p).length = (realPoly p).natDegree - 1 := by
  simp [options,Cluster.degree_eq p hp]

def search (p : List ℤ) : Option (ℤ × ℤ) :=
  (options p).find? (fun g => check p g.1 g.2)


theorem gap_bounds (q : ℚ) (z : ℝ) (hz : 0 ≤ z) (he : (q:ℝ) = z^2) :
    (fastSqrt ⌊q⌋₊ : ℝ) ≤ z ∧ z < (fastSqrt ⌊q⌋₊ : ℝ)+1 := by
  have hq : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q by rw [he]; positivity)
  rw [fastSqrt_eq]
  have hl : (⌊q⌋₊.sqrt : ℚ)^2 ≤ q :=
    le_trans (by exact_mod_cast Nat.sqrt_le' ⌊q⌋₊) (Nat.floor_le hq)
  have hu : q < ((⌊q⌋₊.sqrt : ℚ)+1)^2 := by
    apply (Nat.lt_floor_add_one q).trans_le
    exact_mod_cast (Nat.lt_succ_sqrt' ⌊q⌋₊)
  have h₁ : (⌊q⌋₊.sqrt : ℝ)^2 ≤ (q:ℝ) := by exact_mod_cast hl
  have h₂ : (q:ℝ) < ((⌊q⌋₊.sqrt : ℝ)+1)^2 := by exact_mod_cast hu
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) ⌊q⌋₊.sqrt]

theorem window_estimate (q : ℚ) (x : ℝ) (hl : (q:ℝ)-1 ≤ x) (hu : x ≤ (q:ℝ)+1) :
    InWindow (⌊q⌋-1) x := by
  have hf : (⌊q⌋:ℝ) ≤ (q:ℝ) := by exact_mod_cast Int.floor_le q
  have hg : (q:ℝ) < (⌊q⌋:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one q
  simp only [InWindow,Set.mem_Ico,Int.cast_sub,Int.cast_one]
  constructor <;> linarith

theorem weighted_hits (p : List ℤ) (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : ℝ) (hxy : x ≤ y)
    (hm : (Cluster.center p:ℝ) = (l*x+r*y)/(l+r : ℝ))
    (hv : (spread p:ℝ) = l*r*(y-x)^2) :
    InWindow (weighted p l r).1 x ∧ InWindow (weighted p l r).2 y := by
  let v := spread p / (l*r : ℚ)
  have h : (v:ℝ) = (y-x)^2 := by
    unfold v
    push_cast
    rw [hv]
    field_simp
  obtain ⟨ha,hb⟩ := gap_bounds v (y-x) (by linarith) h
  have hn : 0 < (l:ℝ)+r := by positivity
  have hp : (0:ℝ) < l := by positivity
  have hq : (0:ℝ) < r := by positivity
  unfold weighted
  dsimp only
  constructor <;> apply window_estimate <;> push_cast <;> rw [hm] <;>
    field_simp <;> unfold v at ha hb <;>
    nlinarith [mul_le_mul_of_nonneg_left ha hp.le, mul_le_mul_of_nonneg_left ha hq.le,
      mul_lt_mul_of_pos_left hb hp, mul_lt_mul_of_pos_left hb hq]


theorem two_sites (p : List ℤ) (hp : realPoly p ≠ 0) (hs : (realPoly p).Splits)
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (x y : ℝ) (hxy : x ≤ y)
    (hroots : (realPoly p).roots = Multiset.replicate l x + Multiset.replicate r y) :
    search p ≠ none := by
  have hd : (realPoly p).natDegree = l+r := by
    rw [hs.natDegree_eq_card_roots,hroots]
    simp
  have hm : (Cluster.center p:ℝ) = (l*x+r*y)/(l+r : ℝ) := by
    rw [Cluster.center_eq p hp (by omega) hs,hd,hroots]
    simp [nsmul_eq_mul]
  have hv : (spread p:ℝ) = l*r*(y-x)^2 := by
    rw [spread_eq p hp (by omega) hs,hd,hroots]
    simp [squares,nsmul_eq_mul]
    ring
  let g := weighted p l r
  have hw : InWindow g.1 x ∧ InWindow g.2 y :=
    weighted_hits p l r hl hr x y (by linarith) hm hv
  have hg : check p (align g).1 (align g).2 = true := by
    rw [check_iff p hp]
    constructor
    · exact le_max_left _ _
    · intro z hz
      have hz' := (mem_roots hp).mpr (show (realPoly p).IsRoot z from hz)
      rw [hroots,Multiset.mem_add] at hz'
      rcases hz' with h|h
      · rw [(Multiset.eq_of_mem_replicate h)]
        exact Or.inl hw.1
      · rw [(Multiset.eq_of_mem_replicate h)]
        exact align_hits g x y hxy hw.1 hw.2
  have hmem : align g ∈ options p := by
    simp only [options,Cluster.degree_eq p hp,hd,Nat.add_sub_cancel]
    exact List.mem_map.mpr ⟨l-1,List.mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel hl,show l+r-l=r by omega]⟩
  intro hn
  exact (List.find?_eq_none.mp hn (align g) hmem) hg


def adaptive (p : List ℤ) := solveWith p ((search p).getD (guess p))

theorem adaptive_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (adaptive p).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (adaptive p)).length ≤
      (realPoly p).natDegree * (2*tau p+8)+1 ∧
    (∀ I ∈ (adaptive p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (adaptive p).map cell, I.Contains x :=
  with_spec p _ hp

theorem accepted_path (p : List ℤ) (hp : realPoly p ≠ 0) (h : search p ≠ none) :
    ∃ g, search p = some g ∧ check p g.1 g.2 = true ∧
      3*(options p).length + (3 + (traced p g.1 (g.1+4) 2).2.length +
        (traced p g.2 (g.2+4) 2).2.length) ≤ 3*((realPoly p).natDegree-1)+17 := by
  cases he : search p with
  | none => contradiction
  | some g =>
    refine ⟨g,rfl,?_,?_⟩
    · unfold search at he
      have hg := List.find?_some he
      exact hg
    · rw [options_length p hp]
      exact Nat.add_le_add_left (test_cap p _ _) _


/-- Within-group contribution to the second moment. -/
theorem deviation (s : Multiset ℝ) (m : ℝ) (h : ∀ x ∈ s, |x-m| ≤ 1) :
    0 ≤ squares s - 2*m*s.sum + s.card*m^2 ∧
    squares s - 2*m*s.sum + s.card*m^2 ≤ (s.card:ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [squares]
  | cons a s ih =>
    have hh := ih (fun x hx => h x (by simp [hx]))
    have ha := abs_le.mp (h a (by simp))
    rw [show squares (a ::ₘ s) = a^2 + squares s by simp [squares],
        Multiset.sum_cons,Multiset.card_cons]
    push_cast
    constructor <;> nlinarith [sq_nonneg (a-m),mul_nonneg
      (show 0 ≤ 1-(a-m) by linarith) (show 0 ≤ 1+(a-m) by linarith)]

noncomputable def mean (s : Multiset ℝ) : ℝ := s.sum / s.card

def Tight (s : Multiset ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ 1

theorem mean_eq (s : Multiset ℝ) (hs : 0 < s.card) :
    s.sum = s.card * mean s := by
  unfold mean
  field_simp

theorem tight_mean (s : Multiset ℝ) (hs : 0 < s.card) (ht : Tight s) :
    ∀ x ∈ s, |x-mean s| ≤ 1 := by
  intro x hx
  have h := Cluster.sum_bounds s x (ht x hx)
  rw [mean_eq s hs] at h
  have hn : (0:ℝ) < s.card := by positivity
  rw [abs_le]
  constructor <;> linarith [le_of_mul_le_mul_left h.1 hn,le_of_mul_le_mul_left h.2 hn]

theorem within (s : Multiset ℝ) (hs : 0 < s.card) (ht : Tight s) :
    0 ≤ squares s - s.card*(mean s)^2 ∧
    squares s - s.card*(mean s)^2 ≤ (s.card:ℝ) := by
  have h := deviation s _ (tight_mean s hs ht)
  rw [mean_eq s hs] at h
  constructor <;> linarith

theorem spread_range (p : List ℤ) (hp : realPoly p ≠ 0) (hs : (realPoly p).Splits)
    (L R : Multiset ℝ) (hl : 0 < L.card) (hr : 0 < R.card)
    (ht : Tight L) (hu : Tight R) (he : (realPoly p).roots = L+R) :
    let n : ℝ := L.card + R.card
    let base : ℝ := L.card*R.card*(mean R-mean L)^2
    base ≤ (spread p:ℝ) ∧ (spread p:ℝ) ≤ base+n^2 := by
  have hd : (realPoly p).natDegree = L.card+R.card := by
    rw [hs.natDegree_eq_card_roots,he,Multiset.card_add]
  rw [spread_eq p hp (by omega) hs,he,hd,Multiset.sum_add,
    show squares (L+R) = squares L+squares R by simp [squares],
    mean_eq L hl,mean_eq R hr]
  dsimp only
  push_cast
  have ha := within L hl ht
  have hb := within R hr hu
  have hn : (0:ℝ) ≤ L.card+R.card := by positivity
  constructor
  · linarith [mul_nonneg hn (add_nonneg ha.1 hb.1)]
  · linarith [mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2) hn]

def estimate (p : List ℤ) (l r : ℕ) :=
  fastSqrt ⌊spread p / (l*r : ℚ)⌋₊

theorem estimate_bounds (p : List ℤ) (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : ℝ) (hz : 0 ≤ z)
    (h : (l:ℝ)*r*z^2 ≤ spread p ∧ (spread p:ℝ) ≤ l*r*z^2+(l+r : ℝ)^2) :
    ⌊z⌋₊ ≤ estimate p l r ∧ estimate p l r ≤ ⌊z⌋₊ + (l+r) := by
  let q := spread p / (l*r : ℚ)
  have ha : (1:ℝ) ≤ (l:ℝ)*r := by exact_mod_cast Nat.mul_pos hl hr
  have hb : (0:ℝ) < (l:ℝ)*r := by positivity
  have hq : z^2 ≤ (q:ℝ) ∧ (q:ℝ) ≤ (z+(l+r : ℝ))^2 := by
    unfold q
    push_cast
    rw [le_div_iff₀ hb,div_le_iff₀ hb]
    constructor
    · linarith
    · have hn : (0:ℝ) ≤ l+r := by positivity
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (l+r : ℝ)),
        mul_nonneg (mul_nonneg hz hn) hb.le]
  have h₀ := (sq_nonneg z).trans hq.1
  obtain ⟨hu,hv⟩ := gap_bounds q _ (Real.sqrt_nonneg _) (Real.sq_sqrt h₀).symm
  have hw := Real.sq_sqrt h₀
  have ht := Real.sqrt_nonneg (q:ℝ)
  have h₁ : z ≤ Real.sqrt (q:ℝ) := by nlinarith
  have h₂ : Real.sqrt (q:ℝ) ≤ z+(l+r : ℝ) := by
    have : 0 ≤ z+(l+r : ℝ) := by positivity
    nlinarith
  change ⌊z⌋₊ ≤ fastSqrt ⌊q⌋₊ ∧ fastSqrt ⌊q⌋₊ ≤ ⌊z⌋₊ + (l+r)
  constructor
  · apply Nat.le_of_lt_succ
    exact_mod_cast (show (⌊z⌋₊:ℝ) < (fastSqrt ⌊q⌋₊:ℝ)+1 by linarith [Nat.floor_le hz])
  · apply Nat.le_of_lt_succ
    exact_mod_cast (show (fastSqrt ⌊q⌋₊:ℝ) < (⌊z⌋₊:ℝ)+(l+r : ℝ)+1 by
      linarith [Nat.lt_floor_add_one z])


def candidate (p : List ℤ) (l r k : ℕ) : ℤ × ℤ :=
  let m := Cluster.center p
  align (⌊m-k*r/(l+r : ℚ)⌋-2, ⌊m+k*l/(l+r : ℚ)⌋-1)

theorem positions (m : ℚ) (l r k : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : ℝ) (hm : (m:ℝ) = (l*x+r*y)/(l+r : ℝ))
    (hk : (k:ℝ) ≤ y-x) (hu : y-x < k+1) :
    let a := m-k*r/(l+r : ℚ)
    let b := m+k*l/(l+r : ℚ)
    x ≤ (a:ℝ) ∧ (a:ℝ) ≤ x+1 ∧ y-1 ≤ (b:ℝ) ∧ (b:ℝ) ≤ y := by
  dsimp only
  push_cast
  rw [hm]
  have hp : (0:ℝ) < l := by positivity
  have hq : (0:ℝ) < r := by positivity
  have hn : (0:ℝ) < (l:ℝ)+r := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;>
    nlinarith [mul_le_mul_of_nonneg_left hk hp.le,mul_le_mul_of_nonneg_left hk hq.le,
      mul_lt_mul_of_pos_left hu hp,mul_lt_mul_of_pos_left hu hq]

theorem windows (a b : ℚ) (x y : ℝ) (hxy : x ≤ y)
    (h : x ≤ (a:ℝ) ∧ (a:ℝ) ≤ x+1 ∧ y-1 ≤ (b:ℝ) ∧ (b:ℝ) ≤ y)
    (z : ℝ) (hz : |z-x| ≤ 1 ∨ |z-y| ≤ 1) :
    let g := align (⌊a⌋-2,⌊b⌋-1)
    InWindow g.1 z ∨ InWindow g.2 z := by
  have ha : (⌊a⌋:ℝ) ≤ (a:ℝ) := by exact_mod_cast Int.floor_le a
  have hb : (⌊b⌋:ℝ) ≤ (b:ℝ) := by exact_mod_cast Int.floor_le b
  have hc : (a:ℝ) < (⌊a⌋:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one a
  have hd : (b:ℝ) < (⌊b⌋:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one b
  simp only [align,InWindow,Set.mem_Ico,Int.cast_max,Int.cast_sub,Int.cast_add,
    Int.cast_one,Int.cast_ofNat]
  rcases hz with h₁|h₂
  · have := abs_le.mp h₁
    left; constructor <;> linarith
  · have := abs_le.mp h₂
    by_cases he : z < (⌊a⌋:ℝ)-2+4
    · exact Or.inl ⟨by linarith,he⟩
    right
    exact ⟨max_le (le_of_not_gt he) (by linarith),
      lt_of_lt_of_le (show z < (⌊b⌋:ℝ)-1+4 by linarith) (by gcongr; exact le_max_right _ _)⟩

def trials (p : List ℤ) : List (ℤ × ℤ) :=
  let n := (Height.compact p).length-1
  (List.range (n-1)).flatMap fun i =>
    let l := i+1
    let r := n-l
    let s := estimate p l r
    (List.range (n+1)).map (fun j => candidate p l r (s-j))

def locate (p : List ℤ) := (trials p).find? (fun g => check p g.1 g.2)

theorem trials_length (p : List ℤ) (hp : realPoly p ≠ 0) :
    (trials p).length = ((realPoly p).natDegree-1)*((realPoly p).natDegree+1) := by
  simp [trials,Cluster.degree_eq p hp,List.length_flatMap,List.map_const']

theorem trial_mem (p : List ℤ) (hp : realPoly p ≠ 0)
    (l r k : ℕ) (hl : 0 < l) (hr : 0 < r) (hd : (realPoly p).natDegree = l+r)
    (hk : k ≤ estimate p l r ∧ estimate p l r ≤ k+(l+r)) :
    candidate p l r k ∈ trials p := by
  simp only [trials,Cluster.degree_eq p hp,hd,Nat.add_sub_cancel]
  refine List.mem_flatMap.mpr ⟨l-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hl,show l+r-l=r by omega]
  refine List.mem_map.mpr ⟨estimate p l r-k,List.mem_range.mpr (by omega),?_⟩
  rw [show estimate p l r - (estimate p l r-k) = k by omega]


theorem ordered_clusters (p : List ℤ) (hp : realPoly p ≠ 0) (hs : (realPoly p).Splits)
    (L R : Multiset ℝ) (hl : 0 < L.card) (hr : 0 < R.card)
    (ht : Tight L) (hu : Tight R) (he : (realPoly p).roots = L+R)
    (hxy : mean L ≤ mean R) : locate p ≠ none := by
  have hd : (realPoly p).natDegree = L.card+R.card := by
    rw [hs.natDegree_eq_card_roots,he,Multiset.card_add]
  have hm : (Cluster.center p:ℝ) =
      (L.card*mean L+R.card*mean R)/(L.card+R.card : ℝ) := by
    rw [Cluster.center_eq p hp (by omega) hs,hd,he,Multiset.sum_add,
      mean_eq L hl,mean_eq R hr,Nat.cast_add]
  let k := ⌊mean R-mean L⌋₊
  have hz := sub_nonneg.mpr hxy
  have hb := estimate_bounds p _ _ hl hr _ hz (spread_range p hp hs L R hl hr ht hu he)
  let g := candidate p L.card R.card k
  have hg : g ∈ trials p := trial_mem p hp _ _ _ hl hr hd hb
  have hw := positions _ _ _ k hl hr _ _ hm (Nat.floor_le hz) (Nat.lt_floor_add_one _)
  have hc : check p g.1 g.2 = true := by
    rw [check_iff p hp]
    refine ⟨le_max_left _ _,fun z hz' => ?_⟩
    have hmem := (mem_roots hp).mpr (show (realPoly p).IsRoot z from hz')
    rw [he,Multiset.mem_add] at hmem
    exact windows _ _ _ _ hxy hw z
      (hmem.imp (tight_mean L hl ht z) (tight_mean R hr hu z))
  intro hn
  exact List.find?_eq_none.mp hn g hg hc

theorem two_clusters (p : List ℤ) (hp : realPoly p ≠ 0) (hs : (realPoly p).Splits)
    (L R : Multiset ℝ) (hl : 0 < L.card) (hr : 0 < R.card)
    (ht : Tight L) (hu : Tight R) (he : (realPoly p).roots = L+R) :
    locate p ≠ none := by
  rcases le_total (mean L) (mean R) with h|h
  · exact ordered_clusters p hp hs L R hl hr ht hu he h
  · exact ordered_clusters p hp hs R L hr hl hu ht (he.trans (add_comm _ _)) h

def coverClusters (p : List ℤ) := solveWith p ((locate p).getD (guess p))

theorem coverClusters_spec (p : List ℤ) (hp : realPoly p ≠ 0) :
    (coverClusters p).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (coverClusters p)).length ≤
      (realPoly p).natDegree * (2*tau p+8)+1 ∧
    (∀ I ∈ (coverClusters p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (coverClusters p).map cell, I.Contains x :=
  with_spec p _ hp

theorem cluster_path (p : List ℤ) (hp : realPoly p ≠ 0) (h : locate p ≠ none) :
    ∃ g, locate p = some g ∧ check p g.1 g.2 = true ∧
      3*(trials p).length + (3 + (traced p g.1 (g.1+4) 2).2.length +
        (traced p g.2 (g.2+4) 2).2.length) ≤
        3*((realPoly p).natDegree-1)*((realPoly p).natDegree+1)+17 := by
  cases he : locate p with
  | none => contradiction
  | some g =>
    refine ⟨g,rfl,?_,?_⟩
    · unfold locate at he
      have hg := List.find?_some he
      exact hg
    · rw [trials_length p hp,mul_assoc 3]
      exact Nat.add_le_add_left (test_cap p _ _) _

end TwoGroups

namespace SturmCost
open Height

variable {t d : ℕ} {p q : List ℚ}

theorem deriv_length (p : List ℚ) : (polyDeriv p).length ≤ p.length := by
  cases p <;> simp [polyDeriv]

theorem chain_go (k : ℕ) (hp : FitsQ t p) (hq : FitsQ t q)
    (hl : p.length ≤ d) (hr : q.length ≤ d) (ht : 0 < t) :
    (polySturmSeq.go k p q).length ≤ k ∧
    ∀ s ∈ polySturmSeq.go k p q, s.length ≤ d ∧ FitsQ ((9^d)^k*t) s := by
  induction k generalizing t p q with
  | zero => simp [polySturmSeq.go]
  | succ k ih =>
    have ha := (trim p).length_le.trans hl
    have hb := (trim q).length_le.trans hr
    have hv := division hp.trimmed hq.trimmed ht ha
    have hm := hq.trimmed.mono (show t ≤ 9^d*t from Nat.le_mul_of_pos_left _ (by positivity))
    have hn : (polyNeg (polyDivMod (polyTrim p) (polyTrim q)).2).length ≤ d := by
      rw [polyNeg,List.length_map]
      exact hv.2.2.trans ha
    have hh := ih hm (neg hv.2.1) hb hn (by positivity)
    have htop := hp.trimmed.mono
      (show t ≤ (9^d)^k*(9^d*t) from
        (Nat.le_mul_of_pos_left t (show 0 < 9^d by positivity)).trans
          (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [polySturmSeq.go,pow_succ,mul_assoc]
    cases he : polyTrim p with
    | nil => simp
    | cons a xs =>
      rw [he] at ha htop hh
      cases hf : polyTrim q with
      | nil => simpa using (show (a::xs).length ≤ d ∧ _ from ⟨ha,htop⟩)
      | cons b ys =>
        rw [hf] at hh
        refine ⟨Nat.succ_le_succ hh.1,fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl|h
        · exact ⟨ha,htop⟩
        exact hh.2 _ h

def chain (p : List ℚ) := polySturmSeq p (polyDeriv p)
def chainBits (d t : ℕ) := (9^d)^(d+2)*(2*t)

theorem chain_size (hp : FitsQ t p) (hl : p.length ≤ d) (ht : d < t) :
    (chain p).length ≤ d+2 ∧ ∀ s ∈ chain p, s.length ≤ d ∧ FitsQ (chainBits d t) s := by
  have hb := deriv_size hp (hl.trans ((ht.le).trans Nat.lt_two_pow_self.le))
  have hr := (trim (polyDeriv p)).length_le.trans ((deriv_length p).trans hl)
  have h := chain_go ((polyTrim (polyDeriv p)).length+2)
    (hp.trimmed.mono (by omega)) hb.trimmed ((trim p).length_le.trans hl) hr (by omega)
  refine ⟨h.1.trans (by omega),fun s hs => ?_⟩
  obtain ⟨ha,hb⟩ := h.2 s hs
  exact ⟨ha,hb.mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by omega)))⟩

theorem horner_size (hp : FitsQ t p) (ht : 0 < t) (x : ℚ) (hx : Small t x) :
    Small (5^p.length*t) (polyEval p x) := by
  induction p with
  | nil => exact Height.zero _
  | cons a p ih =>
    have hh := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hu : t ≤ 5^p.length*t := Nat.le_mul_of_pos_left _ (by positivity)
    have hm := times (hx.mono hu) hh
    have ha := (hp a (by simp)).mono (show t ≤ 2*(5^p.length*t) by omega)
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (plus ha hm).mono (by omega)


abbrev Request := List ℚ × ℚ

/-- Requests to Horner evaluation, in order, including vanishing derivatives. -/
def side (left : Bool) (x : ℚ) : ℕ → List ℚ → SignType × List Request
  | 0, _ => (0,[])
  | k+1, s =>
    let v := polyEval s x
    if v == 0 then
      let next := side left x k (polyDeriv s)
      (if left then -next.1 else next.1, (s,x)::next.2)
    else (if left then SignType.sign v else ratSign v, [(s,x)])

theorem side_eq (x : ℚ) (k : ℕ) (s : List ℚ) :
    (side true x k s).1 = polyDerivSignLeft.go k s x ∧
    (side false x k s).1 = polyDerivSignRight.go k s x := by
  induction k generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨hl,hr⟩ := ih (polyDeriv s)
    simp only [side,polyDerivSignLeft.go,polyDerivSignRight.go]
    split <;> simp [hl,hr]

def requests (left : Bool) (x : ℚ) (s : List ℚ) :=
  side left x (polyTrim s).length (polyTrim s)

def Valid (d t : ℕ) (v : Request) : Prop :=
  v.1.length ≤ d ∧ FitsQ t v.1 ∧ Small t v.2

theorem side_bound (left : Bool) (x : ℚ) (k : ℕ)
    (hp : FitsQ t p) (hl : p.length ≤ d) (ht : d < t) (hx : Small t x) :
    (side left x k p).2.length ≤ k ∧
    ∀ v ∈ (side left x k p).2, Valid d (2^k*t) v := by
  induction k generalizing p t with
  | zero => simp [side]
  | succ k ih =>
    have hd := deriv_size hp (hl.trans (ht.le.trans Nat.lt_two_pow_self.le))
    have hh := ih hd ((deriv_length p).trans hl) (by omega) (hx.mono (by omega))
    have hu : t ≤ 2^k*(2*t) :=
      (show t ≤ 2*t by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hv : Valid d (2^k*(2*t)) (p,x) := ⟨hl,hp.mono hu,hx.mono hu⟩
    rw [side,pow_succ,mul_assoc]
    split
    · refine ⟨Nat.succ_le_succ hh.1,fun v h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact hv
      exact hh.2 _ h
    · simpa using hv

def batch (left : Bool) (x : ℚ) (ss : List (List ℚ)) :=
  (ss.map (fun s => (requests left x s).1),
    ss.flatMap (fun s => (requests left x s).2))

theorem batch_bound (left : Bool) (x : ℚ) (ss : List (List ℚ))
    (hs : ∀ s ∈ ss, s.length ≤ d ∧ FitsQ t s) (ht : d < t) (hx : Small t x) :
    (batch left x ss).2.length ≤ ss.length*d ∧
    ∀ v ∈ (batch left x ss).2, Valid d (2^d*t) v := by
  induction ss with
  | nil => simp [batch]
  | cons s ss ih =>
    obtain ⟨hl,hp⟩ := hs s (by simp)
    have hh := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hlen := (trim s).length_le.trans hl
    have hu := side_bound left x (polyTrim s).length hp.trimmed hlen ht hx
    simp only [batch,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    constructor
    · rw [Nat.add_comm]
      exact Nat.add_le_add hh.1 (hu.1.trans hlen)
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨h₁,h₂,h₃⟩ := hu.2 v h
      have he := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (show 0 < 2 by decide) hlen)
      exact ⟨h₁,h₂.mono he,h₃.mono he⟩
    exact hh.2 _ h


def inspectIco (p : List ℚ) (a b : ℚ) : Bool × List Request :=
  if a < b then
    if p.all (· == 0) then (false,[]) else
      let ss := chain p
      let l := batch false a ss
      let r := batch true b ss
      let n := signListVar l.1 - List.signVariations r.1 +
        (if polyEval p a == 0 then 1 else 0)
      (n == 0, l.2 ++ r.2 ++ [(p,a)])
  else (true,[])

theorem inspect_eq (p : List ℚ) (a b : ℚ) :
    (inspectIco p a b).1 = polyNoRootIcoBool p a b := by
  have hl : ∀ s, (requests true b s).1 = polyDerivSignLeft s b :=
    fun s => (side_eq b (polyTrim s).length (polyTrim s)).1
  have hr : ∀ s, (requests false a s).1 = polyDerivSignRight s a :=
    fun s => (side_eq a (polyTrim s).length (polyTrim s)).2
  by_cases h : a < b
  · cases he : p.all (· == 0) <;>
      simp [inspectIco,polyNoRootIcoBool,polyDistinctRootCountIco,h,he,chain,
        batch,hl,hr,polySignVarRight,polySignVarLeft]
  · simp [inspectIco,polyNoRootIcoBool,h]


def maxCalls (d : ℕ) := (d+2)*d + (d+2)*d + 1
def requestBits (d t : ℕ) := 2^d * chainBits d t

theorem inspect_bound (a b : ℚ) (hp : FitsQ t p) (hl : p.length ≤ d)
    (ht : d < t) (ha : Small t a) (hb : Small t b) :
    (inspectIco p a b).2.length ≤ maxCalls d ∧
    ∀ v ∈ (inspectIco p a b).2, Valid d (requestBits d t) v := by
  have hu : t ≤ chainBits d t := (show t ≤ 2*t by omega).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hv : t ≤ requestBits d t := hu.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨hc,hs⟩ := chain_size hp hl ht
  have h₁ := batch_bound false a _ hs (ht.trans_le hu) (ha.mono hu)
  have h₂ := batch_bound true b _ hs (ht.trans_le hu) (hb.mono hu)
  rw [inspectIco]
  split
  · split
    · simp
    simp only [List.length_append,List.length_singleton]
    constructor
    · exact Nat.add_le_add_right (Nat.add_le_add
        (h₁.1.trans (Nat.mul_le_mul_right d hc)) (h₂.1.trans (Nat.mul_le_mul_right d hc))) 1
    intro v h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with (h|h)|rfl
    · exact h₁.2 _ h
    · exact h₂.2 _ h
    · exact ⟨hl,hp.mono hv,ha.mono hv⟩
  · simp

theorem inspect_values (a b : ℚ) (hp : FitsQ t p) (hl : p.length ≤ d)
    (ht : d < t) (ha : Small t a) (hb : Small t b)
    (v : Request) (h : v ∈ (inspectIco p a b).2) :
    Small (5^d*requestBits d t) (polyEval v.1 v.2) := by
  obtain ⟨hs,hp',hx⟩ := (inspect_bound a b hp hl ht ha hb).2 v h
  have ht' : 0 < t := by omega
  exact (horner_size hp' (by unfold requestBits chainBits; positivity) _ hx).mono
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))


def encode (x : ℚ) : Fraction := ⟨x.num,x.den,by exact_mod_cast x.den_pos⟩

theorem encode_value (x : ℚ) : (encode x).value = x := by
  simp only [encode,Fraction.value,Int.cast_natCast,Rat.num_div_den]

theorem encode_size (x : ℚ) (hx : Small t x) : (encode x).bits ≤ 2*t+4 := by
  have hh (n : ℕ) (h : n ≤ 2^t) : n.size ≤ t+1 := Nat.size_le.mpr (by
    rw [pow_succ]
    have : 0 < (2:ℕ)^t := by positivity
    omega)
  have hn := hh _ hx.1
  have hd := hh _ hx.2
  simp only [encode,Fraction.bits,length_intBits,Int.natAbs_natCast]
  omega

abbrev Args := Fraction × Fraction
def width (z : Args) := z.1.bits + z.2.bits
def inputStore (z : Args) : Cmd.Store :=
  fun i => if i < 2 then z.1.store i else z.2.store (i-2)

structure Step where
  product : Args
  addition : Args

def evalTrace (A : Arithmetic) (x : ℚ) : List ℚ → Fraction × List Step
  | [] => (encode 0,[])
  | a::s =>
    let z := evalTrace A x s
    let m := (encode x,z.1)
    let b := (encode a,A.mul.out m)
    (A.add.out b,⟨m,b⟩::z.2)

theorem eval_correct (A : Arithmetic) (x : ℚ) (s : List ℚ) :
    (evalTrace A x s).1.value = polyEval s x ∧ (evalTrace A x s).2.length = s.length := by
  induction s with
  | nil => exact ⟨encode_value _,rfl⟩
  | cons a s ih =>
    simp only [evalTrace,A.add.correct,A.mul.correct,encode_value,polyEval_cons,
      ih.1,List.length_cons,ih.2,and_self]

theorem eval_size (A : Arithmetic) (x : ℚ) (hx : Small t x) (hp : FitsQ t p) :
    let m := 16^p.length*(2*t+4)
    (evalTrace A x p).1.bits ≤ m ∧
    ∀ s ∈ (evalTrace A x p).2, width s.product ≤ m ∧ width s.addition ≤ m := by
  induction p with
  | nil => simpa [evalTrace] using encode_size 0 (Height.zero t)
  | cons a p ih =>
    obtain ⟨hh,ht⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have he : 2*t+4 ≤ 16^p.length*(2*t+4) := Nat.le_mul_of_pos_left _ (by positivity)
    have ha := encode_size a (hp a (by simp))
    have hb := encode_size x hx
    have hm := A.mul.size (encode x,(evalTrace A x p).1)
    have hs := A.add.size (encode a,A.mul.out (encode x,(evalTrace A x p).1))
    dsimp only at hm hs
    simp only [evalTrace,List.length_cons,pow_succ',mul_assoc]
    constructor
    · omega
    intro s h
    rcases List.mem_cons.mp h with rfl|h
    · simp only [width]; constructor <;> omega
    · have := ht s h
      constructor <;> omega

def schedule (A : Arithmetic) (vs : List Request) : List Step :=
  vs.flatMap fun v => (evalTrace A v.2 v.1).2

theorem schedule_size (A : Arithmetic) (vs : List Request)
    (h : ∀ v ∈ vs, Valid d t v) :
    (schedule A vs).length ≤ vs.length*d ∧
    ∀ s ∈ schedule A vs, width s.product ≤ 16^d*(2*t+4) ∧ width s.addition ≤ 16^d*(2*t+4) := by
  induction vs with
  | nil => simp [schedule]
  | cons v vs ih =>
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨hl,hp,hx⟩ := h v (by simp)
    simp only [schedule,List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.succ_mul]
    constructor
    · rw [(eval_correct A v.2 v.1).2,Nat.add_comm]
      exact Nat.add_le_add hh.1 hl
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · have hm := Nat.mul_le_mul_right (2*t+4) (Nat.pow_le_pow_right (show 0 < 16 by decide) hl)
      have ht := (eval_size A _ hx hp).2 s hs
      exact ⟨ht.1.trans hm,ht.2.trans hm⟩
    exact hh.2 s hs


def RunsFor {op : ℚ → ℚ → ℚ} (I : BinaryImpl op) (T : Args → ℕ) :=
  ∀ z, Cmd.Runs I.cmd (inputStore z) (T z) (I.out z).store

theorem isolated {op : ℚ → ℚ → ℚ} (I : BinaryImpl op) :
    ∃ (T : Args → ℕ) (B : Budget), RunsFor I T ∧ ∀ z, (T z : ℝ) ≤ B.soft (width z) := by
  obtain ⟨T,cost,runs⟩ := Cmd.affordable_iff.mp I.cost
  obtain ⟨B,h⟩ := cost.to_soft (by
    intro z
    simp only [Fraction.bits,length_intBits]
    omega)
  exact ⟨T,B,runs,h⟩

def charge (T U : Args → ℕ) (s : Step) : ℝ := (T s.product:ℝ) + U s.addition

def evalBudget (d t : ℕ) := 16^d*(2*requestBits d t+4)

theorem endpoint_cost (M : Division.FastMultiply) (d : ℕ) :
    let A := Bridge.arithmetic M
    ∃ (T U : Args → ℕ) (B : Budget), RunsFor A.mul T ∧ RunsFor A.add U ∧
    ∀ (p : List ℚ) (a b : ℚ) (t : ℕ), FitsQ t p → p.length ≤ d → d < t →
      Small t a → Small t b →
      let ss := schedule A (inspectIco p a b).2
      ss.length ≤ maxCalls d*d ∧ (ss.map (charge T U)).sum ≤ B.soft (evalBudget d t) := by
  let A := Bridge.arithmetic M
  obtain ⟨T,D,hr,ht⟩ := isolated A.mul
  obtain ⟨U,E,hs,hu⟩ := isolated A.add
  let K := maxCalls d*d
  refine ⟨T,U,(D.join E).scale ((K:ℝ)+1) (by positivity),hr,hs,?_⟩
  intro p a b t hp hl h ha hb
  obtain ⟨hv,hw⟩ := inspect_bound a b hp hl h ha hb
  obtain ⟨hn,hz⟩ := schedule_size A _ hw
  let ss := schedule A (inspectIco p a b).2
  have hk : ss.length ≤ K := hn.trans (Nat.mul_le_mul_right d hv)
  let m := evalBudget d t
  have hstep (s : Step) (hmem : s ∈ ss) : charge T U s ≤ (D.join E).soft m := by
    obtain ⟨hx,hy⟩ := hz s hmem
    exact (add_le_add ((ht _).trans (D.soft_mono hx))
      ((hu _).trans (E.soft_mono hy))).trans (D.soft_add_le E m)
  refine ⟨hk,?_⟩
  rw [Budget.soft_scale]
  calc
    _ ≤ (ss.map (fun _ => (D.join E).soft m)).sum := List.sum_le_sum hstep
    _ = (ss.length:ℝ)*(D.join E).soft m := by simp [List.map_const']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hk).trans (by linarith)) ((D.join E).soft_nonneg m)


theorem small_integer (z : ℤ) (h : (intBits z).length ≤ t) :
    Small t (z : ℚ) := by
  rw [length_intBits] at h
  simp only [Height.Small,Rat.num_intCast,Rat.den_intCast]
  exact ⟨(Nat.size_le.mp (show z.natAbs.size ≤ t by omega)).le,
    Nat.one_le_pow _ _ (by decide)⟩

def intervalCost (A : Arithmetic) (T U : Args → ℕ) (xs : List ℤ) (I : Interval) : ℝ :=
  ((schedule A (inspectIco (rats xs) I.lo I.hi).2).map (charge T U)).sum

theorem tree_cost (M : Division.FastMultiply) (d : ℕ) :
    let A := Bridge.arithmetic M
    ∃ (T U : Args → ℕ) (B : Budget), RunsFor A.mul T ∧ RunsFor A.add U ∧
    ∀ xs : List ℤ, xs.length ≤ d → realPoly xs ≠ 0 →
      let m := evalBudget d (tau xs+d+3)
      let cost := intervalCost A T U xs
      (∀ I ∈ tests xs, cost I ≤ B.soft m) ∧
      ((tests xs).map cost).sum ≤
        (↑(1+2*(tau xs+2)*(realPoly xs).natDegree : ℕ) : ℝ)*B.soft m := by
  obtain ⟨T,U,B,hm,ha,h⟩ := endpoint_cost M d
  refine ⟨T,U,B,hm,ha,?_⟩
  intro xs hl hp
  let m := evalBudget d (tau xs+d+3)
  let cost := intervalCost (Bridge.arithmetic M) T U xs
  have hc (I : Interval) (hi : I ∈ tests xs) : cost I ≤ B.soft m := by
    obtain ⟨u,v,rfl,_,hu,hv⟩ := tests_size xs I hi
    exact (h (rats xs) u v (tau xs+d+3) ((Height.input xs).mono (by omega))
      (by simpa [rats] using hl) (by omega) (small_integer _ (by omega))
        (small_integer _ (by omega))).2
  refine ⟨hc,?_⟩
  calc
    _ ≤ ((tests xs).map (fun _ => B.soft m)).sum := List.sum_le_sum hc
    _ = ((tests xs).length:ℝ)*B.soft m := by simp [List.map_const']
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tests_count xs hp)) (B.soft_nonneg m)


namespace Horner

def empty : Cmd.Store := fun _ => []

def front (x : Fraction) (s : Cmd.Store) : Cmd.Store
  | 0 => intBits x.a
  | 1 => intBits x.b
  | r+2 => s r

def gap (s : Cmd.Store) : Cmd.Store
  | 0 | 1 => []
  | r+2 => s r

def layout : List ℚ → Cmd.Store
  | [] => empty
  | a::p => front (encode a) (gap (layout p))

def load (x : ℚ) (p : List ℚ) := front (encode x) (layout p)

def liftReg : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i+2 => i+6

theorem lift_inj : Function.Injective liftReg := by
  intro i j h
  match i,j with
  | 0,0 | 1,1 => rfl
  | 0,1 | 1,0 | 0,_+2 | 1,_+2 | _+2,0 | _+2,1 | _+2,_+2 =>
    simp only [liftReg] at h
    omega

theorem lift_frame (x a : Fraction) (s : Cmd.Store) :
    Cmd.graft liftReg (front x s) (front x (front a (gap empty))) =
      front x (front a (gap s)) := by
  funext i
  match i with
  | 0 => exact Cmd.graft_apply lift_inj _ _ 0
  | 1 => exact Cmd.graft_apply lift_inj _ _ 1
  | 2 | 3 | 4 | 5 =>
    apply Function.extend_apply'
    rintro ⟨j,hj⟩
    match j with
    | 0 | 1 | _+2 => simp only [liftReg] at hj; omega
  | i+6 => exact Cmd.graft_apply lift_inj _ _ (i+2)

theorem shift_frame (x : Fraction) (s : Cmd.Store) :
    Cmd.graft (fun i => 2+i) s (front x empty) = front x s := by
  funext i
  rw [Division.graft_block]
  match i with
  | 0 | 1 => rfl
  | i+2 => simp [front]

theorem under {c : Cmd} {s u : Cmd.Store} {t : ℕ} (x : Fraction)
    (h : Cmd.Runs c s t u) :
    Cmd.Runs (c.rename (fun i => 2+i)) (front x s) t (front x u) := by
  have hh := Cmd.Runs.rename (f := fun i => 2+i) (fun _ _ => Nat.add_left_cancel) h (front x empty)
  rwa [shift_frame,shift_frame] at hh

theorem input_eq (x y : Fraction) : inputStore (x,y) = front x y.store := by
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

def duplicate : Cmd := Cmd.copy 0 4 8 ;; Cmd.copy 1 5 8

theorem duplicate_runs (x a y : Fraction) :
    Cmd.Runs duplicate (front x (front a (gap y.store))) (9*x.bits+4)
      (front x (front a (front x y.store))) := by
  let s := front x (front a (gap y.store))
  have h := Cmd.copy_runs (a := 0) (b := 4) (t := 8) (by decide) (by decide) (by decide)
    s (by rfl)
  have g := Cmd.copy_runs (a := 1) (b := 5) (t := 8) (by decide) (by decide) (by decide)
    (Function.update s 4 (s 0 ++ s 4)) (by simp [s,front,gap,Fraction.store])
  apply ((h.seq g).mono ?_).congr
  · funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 =>
      simp [s,front,gap]
  · simp [s,front,Fraction.bits]
    omega


def init : Cmd :=
  (.push 0 false ;; .push 0 false) ;; (.push 1 true ;; .push 1 false)

theorem init_runs : Cmd.Runs init empty 4 (encode 0).store := by
  apply Cmd.Runs.congr (τ := Function.update
    (Function.update empty 0 [false,false]) 1 [false,true])
  · have h := (Cmd.Runs.push (σ := empty) (r := 0) (a := false)).seq
      (Cmd.Runs.push (r := 0) (a := false))
    have g := (h.seq ((Cmd.Runs.push (r := 1) (a := true)).seq
      (Cmd.Runs.push (r := 1) (a := false))))
    apply g.congr
    funext i
    simp [Function.update_apply,empty]
    split_ifs <;> rfl
  · funext i
    match i with
    | 0 | 1 | _+2 => rfl

def program (A : Arithmetic) : ℕ → Cmd
  | 0 => init.rename (fun i => 2+i)
  | n+1 =>
    ((program A n).rename liftReg ;; duplicate) ;;
      ((A.mul.cmd.rename (fun i => 2+i) ;; A.add.cmd).rename (fun i => 2+i))

def time (A : Arithmetic) (T U : Args → ℕ) (x : ℚ) : List ℚ → ℕ
  | [] => 4
  | a::p =>
    let z := (encode x,(evalTrace A x p).1)
    time A T U x p + (9*(encode x).bits+4) + (T z + U (encode a,A.mul.out z))

theorem runs (A : Arithmetic) (T U : Args → ℕ) (hm : RunsFor A.mul T)
    (ha : RunsFor A.add U) (x : ℚ) (p : List ℚ) :
    Cmd.Runs (program A p.length) (load x p) (time A T U x p)
      (front (encode x) (evalTrace A x p).1.store) := by
  induction p with
  | nil => exact under _ init_runs
  | cons a p ih =>
    let y := (evalTrace A x p).1
    let u := (encode x,y)
    have h := Cmd.Runs.rename lift_inj ih (front (encode x) (front (encode a) (gap empty)))
    unfold load at h
    rw [lift_frame,lift_frame] at h
    have m := hm (encode x,y)
    have g := ha (encode a,A.mul.out u)
    rw [input_eq] at m g
    exact (h.seq (duplicate_runs (encode x) (encode a) y)).seq
      (under _ ((under _ m).seq g))


theorem time_eq (A : Arithmetic) (T U : Args → ℕ) (x : ℚ) (p : List ℚ) :
    (time A T U x p : ℝ) =
      ((evalTrace A x p).2.map (charge T U)).sum +
        (p.length:ℝ)*(9*(encode x).bits+4) + 4 := by
  induction p with
  | nil => simp [time,evalTrace]
  | cons a p ih =>
    simp only [time,evalTrace,List.map_cons,List.sum_cons,List.length_cons,charge]
    push_cast
    rw [ih]
    ring

def sizeBound (n t : ℕ) := 16^n*(2*t+4)

theorem soft_runs (M : Division.FastMultiply) (n : ℕ) :
    let A := Bridge.arithmetic M
    ∃ B : Budget, ∀ (p : List ℚ) (x : ℚ) (t : ℕ),
      p.length = n → FitsQ t p → Height.Small t x →
      ∃ (z : Fraction) (T : ℕ), z.value = polyEval p x ∧
        z.bits ≤ sizeBound n t ∧ (T:ℝ) ≤ B.soft (sizeBound n t) ∧
        Cmd.Runs (program A n) (load x p) T (front (encode x) z.store) := by
  let A := Bridge.arithmetic M
  obtain ⟨T,D,hm,ht⟩ := isolated A.mul
  obtain ⟨U,E,ha,hu⟩ := isolated A.add
  let B := (D.join E).join Budget.unit
  refine ⟨B.scale (11*(n:ℝ)+1) (by positivity),?_⟩
  intro p x t hn hp hx
  subst n
  refine ⟨_,_,(eval_correct A x p).1,(eval_size A x hx hp).1,?_,runs A T U hm ha x p⟩
  let m := sizeBound p.length t
  have he : 2*t+4 ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have hw : (m:ℝ) ≤ B.soft m := by
    simpa using (D.join E).soft_le_join_right Budget.unit m
  have hs (s : Step) (h : s ∈ (evalTrace A x p).2) : charge T U s ≤ B.soft m := by
    obtain ⟨hs₁,hs₂⟩ := (eval_size A x hx hp).2 s h
    exact ((add_le_add ((ht _).trans (D.soft_mono hs₁))
      ((hu _).trans (E.soft_mono hs₂))).trans (D.soft_add_le E m)).trans
        ((D.join E).soft_le_join_left Budget.unit m)
  have hc : (((evalTrace A x p).2.map (charge T U)).sum) ≤ (p.length:ℝ)*B.soft m := by
    apply (List.sum_le_sum hs).trans
    simp [List.map_const',(eval_correct A x p).2]
  have hb : ((encode x).bits:ℝ) ≤ m := by exact_mod_cast (encode_size _ hx).trans he
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hd : 9*((encode x).bits:ℝ)+4 ≤ 10*B.soft m := by linarith
  rw [time_eq,Budget.soft_scale]
  change _ ≤ (11*(p.length:ℝ)+1)*B.soft m
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) p.length)]



def padded (d : ℕ) (p : List ℚ) := p ++ List.replicate (d-p.length) (0:ℚ)

theorem pad_eval (d : ℕ) (p : List ℚ) (x : ℚ) :
    polyEval (padded d p) x = polyEval p x := by
  have h (s : List ℚ) (k : ℕ) :
      polyEval (s ++ List.replicate k (0:ℚ)) x = polyEval s x := by
    induction s with
    | nil =>
      rw [List.nil_append]
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,polyEval_cons,ih]
    | cons a s ih => simp [polyEval_cons,ih]
  exact h p _

def requestStore (d : ℕ) (v : Request) := load v.2 (padded d v.1)

/-- One fixed padded program for every evaluation in one half-open Sturm test.
The initial stores for different requests are still supplied separately. -/
theorem batch_runs (M : Division.FastMultiply) (d : ℕ) :
    ∃ B : Budget, ∀ (p : List ℚ) (a b : ℚ) (t : ℕ), FitsQ t p → p.length ≤ d → d < t →
      Height.Small t a → Height.Small t b →
      let vs := (inspectIco p a b).2
      ∃ T : ℕ, (vs.length:ℝ)*T ≤ B.soft (evalBudget d t) ∧
        ∀ v ∈ vs, ∃ z : Fraction, z.value = polyEval v.1 v.2 ∧ z.bits ≤ evalBudget d t ∧
          Cmd.Runs (program (Bridge.arithmetic M) d) (requestStore d v) T
            (front (encode v.2) z.store) := by
  obtain ⟨B,h⟩ := soft_runs M d
  refine ⟨B.scale ((maxCalls d:ℝ)+1) (by positivity),?_⟩
  intro p a b t hp hl ht ha hb
  obtain ⟨hn,hv⟩ := inspect_bound a b hp hl ht ha hb
  refine ⟨⌊B.soft (evalBudget d t)⌋₊,?_,?_⟩
  · rw [Budget.soft_scale]
    exact mul_le_mul ((Nat.cast_le.mpr hn).trans (by linarith))
      (Nat.floor_le (B.soft_nonneg _)) (by positivity) (by positivity)
  intro v hm
  obtain ⟨hs,hq,hx⟩ := hv v hm
  have hlen : (padded d v.1).length = d := by simp [padded]; omega
  have hf : FitsQ (requestBits d t) (padded d v.1) := by
    intro q hq'
    rcases List.mem_append.mp hq' with h₁|h₂
    · exact hq _ h₁
    rw [(List.mem_replicate.mp h₂).2]
    exact Height.zero _
  obtain ⟨z,T,he,hz,htime,hr⟩ := h _ _ _ hlen hf hx
  rw [pad_eval] at he
  exact ⟨z,he,hz,hr.mono (Nat.le_floor htime)⟩

open Polynomial

def mark (s : SignType) : List Bool :=
  if s = 0 then [] else [decide (s = -1)]

/-- Consume the sign and low digit of register 2. Prefix register 4 with
the sign code (empty for zero, false for positive, true for negative). -/
def classify : Cmd :=
  .branch 2 .skip
    (.seq (.pop 2) (.branch 2 .skip
      (.seq (.pop 2) (.branch 2 .skip (.push 4 false) (.push 4 false)))
      (.seq (.pop 2) (.push 4 false))))
    (.seq (.pop 2) (.seq (.pop 2) (.push 4 true)))

def stripped (s : Cmd.Store) := Function.update s 2 (s 2).tail.tail

def marked (s : Cmd.Store) (q : ℚ) :=
  Function.update (stripped s) 4 (mark (SignType.sign q) ++ s 4)

theorem classify_runs (s : Cmd.Store) (z : Fraction) (hs : s 2 = intBits z.a) :
    Cmd.Runs classify s 6 (marked s z.value) := by
  let u := Function.update s 2 (s 2).tail
  have h₁ : Cmd.Runs (.pop 2) s 1 u := .pop
  have h₂ : Cmd.Runs (.pop 2) u 1 (stripped s) := by
    apply Cmd.Runs.pop.congr
    simp [u,stripped]
  have hp : (0:ℚ) < z.b := by exact_mod_cast z.pos
  have hpush (b : Bool) (h : mark (SignType.sign z.value) = [b]) :
      Cmd.Runs (.push 4 b) (stripped s) 1 (marked s z.value) := by
    apply Cmd.Runs.push.congr
    simp [marked,h,stripped]
  unfold classify
  refine Cmd.Runs.branch (T := 5) ?_
  rw [hs,intBits]
  rcases lt_trichotomy z.a 0 with hn|hz|hp'
  · rw [decide_eq_true hn,Cmd.select]
    have he : z.value < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hp
    exact (h₁.seq (h₂.seq (hpush true (by simp [sign_neg he,mark])))).mono (by decide)
  · rw [hz]
    change Cmd.Runs (.seq (.pop 2) _) s 5 _
    refine h₁.seq (Cmd.Runs.branch (T := 3) ?_)
    have hu : u 2 = [false] := by simp [u,hs,hz,intBits,natBits]
    rw [hu,Cmd.select]
    refine h₂.seq (Cmd.Runs.branch (T := 1) ?_)
    have hv : stripped s 2 = [] := by simp [stripped,hs,hz,intBits,natBits]
    rw [hv,Cmd.select]
    apply (Cmd.Runs.skip.mono (by decide : 0 ≤ 1)).congr
    have he : z.value = 0 := by simp [Fraction.value,hz]
    simp [marked,he,mark,stripped]
  · rw [decide_eq_false (not_lt.mpr hp'.le),Cmd.select]
    refine h₁.seq (Cmd.Runs.branch (T := 3) ?_)
    have he : 0 < z.value := div_pos (by exact_mod_cast hp') hp
    have h := hpush false (by simp [sign_pos he,mark])
    have hu : u 2 = natBits z.a.natAbs := by simp [u,hs,intBits]
    have hv : stripped s 2 = (u 2).tail := by simp [u,stripped]
    have hn : value (u 2) ≠ 0 := by rw [hu,value_natBits]; omega
    cases hb : u 2 with
    | nil => rw [hb] at hn; exact (hn rfl).elim
    | cons b l =>
      cases b with
      | true => exact (h₂.seq h).mono (by decide)
      | false =>
        refine h₂.seq (Cmd.Runs.branch (T := 1) ?_)
        rw [hv,hb,List.tail_cons]
        cases l with
        | nil => rw [hb] at hn; exact (hn rfl).elim
        | cons c l => cases c <;> exact h

open Height

theorem signed_batch_runs (M : Division.FastMultiply) (d : ℕ) :
    ∃ B : Budget, ∀ (p : List ℚ) (a b : ℚ) (t : ℕ), FitsQ t p → p.length ≤ d → d < t →
      Height.Small t a → Height.Small t b →
      let vs := (inspectIco p a b).2
      ∃ T : ℕ, (vs.length:ℝ)*T ≤ B.soft (evalBudget d t) ∧
        ∀ v ∈ vs, ∃ s : Cmd.Store, s 4 = mark (SignType.sign (polyEval v.1 v.2)) ∧
          Cmd.Runs (.seq (program (Bridge.arithmetic M) d) classify) (requestStore d v) T s := by
  obtain ⟨B,h⟩ := batch_runs M d
  let C := Budget.unit.scale (6*(maxCalls d:ℝ)+1) (by positivity)
  refine ⟨B.join C,?_⟩
  intro p a b t hp hl ht ha hb
  obtain ⟨T,hT,hr⟩ := h p a b t hp hl ht ha hb
  refine ⟨T+6,?_,?_⟩
  · have hn := (inspect_bound a b hp hl ht ha hb).1
    have hm : (1:ℝ) ≤ evalBudget d t := by
      exact_mod_cast (show 1 ≤ evalBudget d t by unfold evalBudget; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    push_cast
    rw [mul_add]
    apply (add_le_add hT _).trans (B.soft_add_le C _)
    unfold C
    rw [Budget.soft_scale]
    have hw : ((inspectIco p a b).2.length:ℝ) ≤ maxCalls d := by exact_mod_cast hn
    simp only [Budget.soft_unit]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (maxCalls d)) (sub_nonneg.mpr hm)]
  intro v hv
  obtain ⟨z,he,_,hz⟩ := hr v hv
  refine ⟨_,?_,hz.seq (classify_runs _ z rfl)⟩
  simp [marked,he,front,Fraction.store]


/-- Registers from i onwards contain the signs of the requested evaluations. -/
def Ready (s : Cmd.Store) (i : ℕ) (vs : List Request) : Prop :=
  ∀ j v, vs[j]? = some v → s (i+j) = mark (SignType.sign (polyEval v.1 v.2))

theorem ready_append (s : Cmd.Store) (i : ℕ) (xs ys : List Request)
    (h : Ready s i (xs ++ ys)) : Ready s i xs ∧ Ready s (i+xs.length) ys := by
  constructor
  · intro j v hv
    apply h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose,hv]
  · intro j v hv
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hv]

theorem rat_sign_eq (q : ℚ) : ratSign q = SignType.sign q := by
  unfold ratSign
  cases h : q.num with
  | ofNat n =>
    cases n with
    | zero => simp [Rat.num_eq_zero.mp h]
    | succ n => rw [sign_pos (Rat.num_pos.mp (h ▸ Nat.cast_pos.mpr (Nat.succ_pos n)))]
  | negSucc n => rw [sign_neg (Rat.num_neg.mp (by omega : q.num < 0))]

/-- Read successive derivative signs until the first nonzero value.
The continuation receives the side sign and the next unread register. -/
def readSide (left : Bool) : ℕ → ℕ → (SignType → ℕ → Cmd) → Cmd
  | 0, i, k => k 0 i
  | n+1, i, k => .branch i
      (readSide left n (i+1) (fun a j => k (if left then -a else a) j))
      (k 1 (i+1)) (k (-1) (i+1))

theorem readSide_runs (left : Bool) (x : ℚ) (n : ℕ) (p : List ℚ)
    (i : ℕ) (k : SignType → ℕ → Cmd) (s u : Cmd.Store) (T : ℕ)
    (h : Ready s i (side left x n p).2)
    (hk : Cmd.Runs (k (side left x n p).1 (i+(side left x n p).2.length)) s T u) :
    Cmd.Runs (readSide left n i k) s (T+n) u := by
  induction n generalizing p i k with
  | zero => simpa [readSide,side] using hk
  | succ n ih =>
    have hs : s i = mark (SignType.sign (polyEval p x)) := by
      change s (i+0) = _
      apply h 0 (p,x)
      rw [side]
      split <;> rfl
    rw [readSide,Nat.add_succ]
    refine Cmd.Runs.branch ?_
    rw [hs]
    rw [side] at hk h
    split at hk
    · rename_i hz
      rw [ite_eq_left hz] at h
      rw [beq_iff_eq.mp hz]
      have hh := (ready_append s i [(p,x)] (side left x n (polyDeriv p)).2 h).2
      refine ih (polyDeriv p) (i+1) (fun a j => k (if left then -a else a) j) hh ?_
      simp only [List.length_cons] at hk
      rw [show i+1+(side left x n (polyDeriv p)).2.length = i+((side left x n (polyDeriv p)).2.length+1) by omega]
      exact hk
    · rename_i hz
      simp only [rat_sign_eq,ite_self,List.length_singleton] at hk
      rcases lt_or_gt_of_ne (show polyEval p x ≠ 0 from fun he => hz (beq_iff_eq.mpr he)) with hn|hp
      · rw [sign_neg hn] at hk ⊢
        exact hk.mono (Nat.le_add_right T n)
      · rw [sign_pos hp] at hk ⊢
        exact hk.mono (Nat.le_add_right T n)

def shape (ss : List (List ℚ)) := ss.map (fun p => (polyTrim p).length)

def readBatch (left : Bool) : List ℕ → ℕ → (List SignType → ℕ → Cmd) → Cmd
  | [], i, k => k [] i
  | n::ns, i, k => readSide left n i fun a j =>
      readBatch left ns j fun l r => k (a::l) r

theorem readBatch_runs (left : Bool) (x : ℚ) (ss : List (List ℚ)) (i : ℕ)
    (k : List SignType → ℕ → Cmd) (s u : Cmd.Store) (T : ℕ)
    (h : Ready s i (batch left x ss).2)
    (hk : Cmd.Runs (k (batch left x ss).1 (i+(batch left x ss).2.length)) s T u) :
    Cmd.Runs (readBatch left (shape ss) i k) s (T+(shape ss).sum) u := by
  induction ss generalizing i k with
  | nil => simpa [batch,shape,readBatch] using hk
  | cons p ss ih =>
    have hh := ready_append s i (requests left x p).2 (batch left x ss).2 h
    rw [show shape (p::ss) = (polyTrim p).length :: shape ss by rfl,readBatch,List.sum_cons,
      Nat.add_comm (polyTrim p).length,← Nat.add_assoc]
    refine readSide_runs left x _ (polyTrim p) _ _ _ _ _ hh.1 ?_
    refine ih _ (fun l r => k ((requests left x p).1 :: l) r) hh.2 ?_
    simpa only [batch,List.flatMap_cons,List.map_cons,List.length_append,Nat.add_assoc,requests] using hk

/-- Finite decision tree for the nondegenerate half-open interval test.
Register 0 is the output, and the sign registers start at 1. -/
def decideSigns (ns : List ℕ) : Cmd :=
  readBatch false ns 1 fun l i =>
    readBatch true ns i fun r j =>
      let c := Cmd.push 0 (signListVar l - List.signVariations r == 0)
      .branch j (.push 0 false) c c

theorem decideSigns_runs (p : List ℚ) (a b : ℚ) (hab : a < b)
    (hp : p.all (· == 0) = false) (s : Cmd.Store)
    (h : Ready s 1 (inspectIco p a b).2) :
    Cmd.Runs (decideSigns (shape (chain p))) s (2+(shape (chain p)).sum+(shape (chain p)).sum)
      (Function.update s 0 (polyNoRootIcoBool p a b :: s 0)) := by
  rw [← inspect_eq]
  simp only [inspectIco,hab,ite_true,hp,Bool.false_eq_true,ite_false] at h ⊢
  let l := batch false a (chain p)
  let r := batch true b (chain p)
  obtain ⟨hlr,he⟩ := ready_append s 1 (l.2 ++ r.2) [(p,a)] h
  obtain ⟨hl,hr⟩ := ready_append s 1 l.2 r.2 hlr
  unfold decideSigns
  refine readBatch_runs false a (chain p) _ _ _ _ _ hl ?_
  refine readBatch_runs true b (chain p) _ _ _ _ _ hr ?_
  refine Cmd.Runs.branch (T := 1) ?_
  have hs := he 0 (p,a) rfl
  simp only [List.length_append, Nat.add_zero, ← Nat.add_assoc,l,r] at hs
  rw [hs]
  rcases lt_trichotomy (polyEval p a) 0 with hn|hz|hp'
  · rw [sign_neg hn,beq_eq_false_iff_ne.mpr hn.ne]
    exact Cmd.Runs.push
  · rw [hz]
    simp [Cmd.select,mark,Cmd.Runs.push]
  · rw [sign_pos hp',beq_eq_false_iff_ne.mpr hp'.ne']
    exact Cmd.Runs.push

theorem shape_bound (p : List ℚ) (d t : ℕ) (hp : FitsQ t p) (hl : p.length ≤ d)
    (ht : d < t) : (shape (chain p)).sum ≤ (d+2)*d := by
  obtain ⟨hc,hs⟩ := chain_size hp hl ht
  have hm : (shape (chain p)).sum ≤ ((chain p).map (fun _ => d)).sum := by
    unfold shape
    apply List.sum_le_sum
    intro q hq
    exact (trim q).length_le.trans (hs q hq).1
  simp only [List.map_const',List.sum_replicate,smul_eq_mul] at hm
  exact hm.trans (Nat.mul_le_mul_right d hc)

/-- The two flags and the trimmed chain lengths are supplied by preprocessing. -/
def inspectCmd (ordered zero : Bool) (ns : List ℕ) : Cmd :=
  if ordered then if zero then .push 0 false else decideSigns ns else .push 0 true

theorem inspectCmd_runs (p : List ℚ) (a b : ℚ) (d t : ℕ) (hp : FitsQ t p)
    (hl : p.length ≤ d) (ht : d < t) (s : Cmd.Store)
    (h : Ready s 1 (inspectIco p a b).2) :
    Cmd.Runs (inspectCmd (decide (a < b)) (p.all (· == 0)) (shape (chain p)))
      s (maxCalls d + 1) (Function.update s 0 (polyNoRootIcoBool p a b :: s 0)) := by
  by_cases hab : a < b
  · cases hz : p.all (· == 0) with
    | false =>
      simp only [inspectCmd,decide_eq_true hab,ite_true,Bool.false_eq_true,ite_false]
      have hm := shape_bound p d t hp hl ht
      exact (decideSigns_runs p a b hab hz s h).mono (by unfold maxCalls; omega)
    | true =>
      rw [← inspect_eq]
      simp only [inspectCmd,ite_true,inspectIco,hab,hz]
      exact Cmd.Runs.push.mono (by omega)
  · rw [← inspect_eq]
    simp only [inspectCmd,ite_false,inspectIco,hab]
    exact Cmd.Runs.push.mono (by omega)

end Horner
end SturmCost

/-! ## Fixed Sturm dispatch and fast integer root candidates -/

namespace SturmCost.Horner
open Height

/-- All possible trimmed lengths, including the empty chain. -/
def menus (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => [] :: (List.range (d+1)).flatMap fun j => (menus d n).map (j :: ·)

theorem menus_mem (d n : ℕ) (ns : List ℕ) (hn : ns.length ≤ n)
    (hd : ∀ j ∈ ns, j ≤ d) : ns ∈ menus d n := by
  induction n generalizing ns with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : ns.length = 0), menus]
  | succ n ih =>
    rw [menus]
    cases ns with
    | nil => simp
    | cons j js =>
      have hj := hd j (by simp)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨js,ih js (by simpa using hn) (fun z hz =>
          hd z (List.mem_cons_of_mem _ hz)),rfl⟩⟩)

def lookup (k : List ℕ → Cmd) : ℕ → List (List ℕ) → Cmd
  | _, [] => .skip
  | i, a::as => .branch i (lookup k (i+1) as) (k a) (k a)

def Flags (s : Cmd.Store) (ns : List ℕ) (i : ℕ) (xs : List (List ℕ)) : Prop :=
  ∀ j ys, xs[j]? = some ys → s (i+j) = if ns = ys then [true] else []

theorem lookup_runs (k : List ℕ → Cmd) (ns : List ℕ) (i : ℕ) (xs : List (List ℕ))
    (s u : Cmd.Store) (T : ℕ) (hm : ns ∈ xs) (hf : Flags s ns i xs)
    (hr : Cmd.Runs (k ns) s T u) :
    Cmd.Runs (lookup k i xs) s (T+xs.length) u := by
  induction xs generalizing i with
  | nil => simp at hm
  | cons a as ih =>
    rw [lookup,List.length_cons,Nat.add_succ]
    refine Cmd.Runs.branch ?_
    have he := hf 0 a rfl
    rw [Nat.add_zero] at he
    rw [he]
    split
    · next he => subst a; exact hr.mono (Nat.le_add_right _ _)
    · next he =>
      refine ih (i+1) ((List.mem_cons.mp hm).resolve_left he) ?_
      intro j ys hj
      rw [show i+1+j = i+(j+1) by omega]
      exact hf (j+1) ys hj

/-- Slots just after the maximum number of evaluations hold the order and
zero flags, followed by the one-hot encoding of the trimmed chain lengths. -/
def fixedInspect (d : ℕ) : Cmd :=
  let r := maxCalls d + 1
  .branch r (.push 0 true)
    (.branch (r+1) (lookup decideSigns (r+2) (menus d (d+2))) (.push 0 false) (.push 0 false))
    (.branch (r+1) (lookup decideSigns (r+2) (menus d (d+2))) (.push 0 false) (.push 0 false))

def Header (d : ℕ) (p : List ℚ) (a b : ℚ) (s : Cmd.Store) : Prop :=
  let r := maxCalls d + 1
  s r = (if a < b then [true] else []) ∧
    s (r+1) = (if p.all (· == 0) then [true] else []) ∧
    Flags s (shape (chain p)) (r+2) (menus d (d+2))

theorem fixedInspect_runs (d t : ℕ) (p : List ℚ) (a b : ℚ) (hp : FitsQ t p)
    (hl : p.length ≤ d) (ht : d < t) (s : Cmd.Store) (hh : Header d p a b s)
    (h : Ready s 1 (inspectIco p a b).2) :
    Cmd.Runs (fixedInspect d) s (maxCalls d + 1 + (menus d (d+2)).length + 2)
      (Function.update s 0 (polyNoRootIcoBool p a b :: s 0)) := by
  obtain ⟨ha,hz,hf⟩ := hh
  have hr := inspectCmd_runs p a b d t hp hl ht s h
  unfold fixedInspect
  refine Cmd.Runs.branch (T := maxCalls d + 1 + (menus d (d+2)).length + 1) ?_
  rw [ha]
  split
  · next hab =>
    refine Cmd.Runs.branch ?_
    rw [hz]
    cases he : p.all (· == 0) with
    | true =>
      simp only [inspectCmd,decide_eq_true hab,he,ite_true] at hr
      exact hr.mono (Nat.le_add_right _ _)
    | false =>
      simp only [inspectCmd,decide_eq_true hab,he,ite_true,Bool.false_eq_true,ite_false] at hr
      refine lookup_runs decideSigns _ _ _ _ _ _ ?_ hf hr
      obtain ⟨hc,hs⟩ := chain_size hp hl ht
      apply menus_mem
      · simpa [shape] using hc
      intro j hj
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      exact (trim q).length_le.trans (hs q hq).1
  · next hab =>
    simp only [inspectCmd,decide_eq_false hab,Bool.false_eq_true,ite_false] at hr
    exact hr.mono (by omega)

theorem concrete_signed (d : ℕ) :
    ∃ B : Budget, ∀ (p : List ℚ) (a b : ℚ) (t : ℕ), FitsQ t p → p.length ≤ d → d < t →
      Height.Small t a → Height.Small t b →
      let vs := (inspectIco p a b).2
      ∃ T : ℕ, (vs.length:ℝ)*T ≤ B.soft (evalBudget d t) ∧
        ∀ v ∈ vs, ∃ s : Cmd.Store, s 4 = mark (SignType.sign (polyEval v.1 v.2)) ∧
          Cmd.Runs (.seq (program (Bridge.arithmetic Division.fastMultiply) d) classify)
            (requestStore d v) T s :=
  signed_batch_runs Division.fastMultiply d

end SturmCost.Horner

/-! ## Newton steps away from the roots of the derivatives

No distance between two algebraic roots is used as input. The recursive
algorithm will retain the candidates for all derivatives. If a root is not
already near a candidate, this supplies a neighborhood where every nonzero
derivative has constant sign. -/
namespace Fast

/-- No nonzero member of a derivative chain has a root on the closed ball.
The recursion also witnesses termination of the chain. -/
def Clear : ℕ → Polynomial ℝ → ℝ → ℝ → Prop
  | 0, p, _, _ => p = 0
  | n+1, p, x, r =>
      (p = 0 ∨ ∀ y : ℝ, |y-x| ≤ r → p.eval y ≠ 0) ∧ Clear n p.derivative x r

theorem Clear.shrink {n : ℕ} {p : Polynomial ℝ} {x y r s : ℝ}
    (h : Clear n p x r) (he : |y-x| + s ≤ r) : Clear n p y s := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    rw [Clear] at h ⊢
    refine ⟨h.1.imp_right fun hz z hzy => hz z ?_,ih h.2⟩
    linarith [abs_sub_le z y x]

theorem Clear.free {n : ℕ} {p : Polynomial ℝ} {x r : ℝ}
    (h : Clear n p x r) (hp : p ≠ 0) {y : ℝ} (hy : |y-x| ≤ r) :
    p.eval y ≠ 0 := by
  cases n with
  | zero => exact (hp h).elim
  | succ n =>
    rw [Clear] at h
    exact (h.1.resolve_left hp) y hy

theorem inside {a b c x r : ℝ} (ha : |a-x| ≤ r) (hb : |b-x| ≤ r)
    (hc : c ∈ Set.Icc a b) : |c-x| ≤ r := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [hc.1,hc.2]

/-- A mean value with the evaluation point inside the interval in either
orientation, including coincident endpoints. -/
theorem mean (p : Polynomial ℝ) (a b x r : ℝ) (ha : |a-x| ≤ r) (hb : |b-x| ≤ r) :
    ∃ c : ℝ, |c-x| ≤ r ∧
      p.eval b - p.eval a = p.derivative.eval c * (b-a) := by
  have aux (u v : ℝ) (hu : |u-x| ≤ r) (hv : |v-x| ≤ r) (huv : u < v) :
      ∃ c : ℝ, |c-x| ≤ r ∧
        p.eval v - p.eval u = p.derivative.eval c * (v-u) := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun z => p.eval z)
      (fun z => p.derivative.eval z) huv p.continuous.continuousOn (fun z _ => p.hasDerivAt z)
    exact ⟨c,inside hu hv ⟨hc.1.le,hc.2.le⟩,
      ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp he).symm⟩
  rcases lt_trichotomy a b with h|h|h
  · exact aux a b ha hb h
  · exact ⟨a,ha,by simp [h]⟩
  obtain ⟨c,hc,he⟩ := aux b a hb ha h
  exact ⟨c,hc,by linarith⟩

theorem same_sign {n : ℕ} {p : Polynomial ℝ} {x r u v : ℝ}
    (h : Clear n p x r) (hp : p ≠ 0) (hu : |u-x| ≤ r) (hv : |v-x| ≤ r) :
    0 < p.eval u * p.eval v := by
  have aux (a b : ℝ) (ha : |a-x| ≤ r) (hb : |b-x| ≤ r)
      (hl : p.eval a ≤ 0) (hr : 0 ≤ p.eval b) : False := by
    rcases le_total a b with hab|hab
    · obtain ⟨c,hc,he⟩ := p.intermediate_value_Icc hab (show 0 ∈ Set.Icc _ _ from ⟨hl,hr⟩)
      exact h.free hp (inside ha hb hc) he
    · obtain ⟨c,hc,he⟩ := p.intermediate_value_Icc' hab (show 0 ∈ Set.Icc _ _ from ⟨hl,hr⟩)
      exact h.free hp (inside hb ha hc) he
  rcases lt_or_gt_of_ne (h.free hp hu) with hl|hl <;>
    rcases lt_or_gt_of_ne (h.free hp hv) with hr|hr
  · exact mul_pos_of_neg_of_neg hl hr
  · exact (aux _ _ hu hv hl.le hr.le).elim
  · exact (aux _ _ hv hu hr.le hl.le).elim
  · exact mul_pos hl hr

def SlopeBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ (p : Polynomial ℝ) (x R : ℝ), 0 < R → Clear n p x R →
    |p.derivative.eval x| * R ≤ C * |p.eval x|

/-- On a ball of radius at most R/(8C), the maximum is at most twice
each absolute value. Retaining the distance factor gives a Lipschitz bound. -/
theorem variation {n : ℕ} {p : Polynomial ℝ} {x R r C : ℝ}
    (hs : SlopeBound n C) (hC : 1 ≤ C) (hR : 0 < R) (hr : 0 ≤ r)
    (hsmall : 8*C*r ≤ R) (h : Clear n p x R) :
    ∀ a b : ℝ, |a-x| ≤ r → |b-x| ≤ r →
      |p.eval b| ≤ 2*|p.eval a| ∧
      |p.eval b-p.eval a| * R ≤ 4*C*|p.eval a| * |b-a| := by
  have hc : 0 ≤ C := by linarith
  have hhalf : r ≤ R/2 := by nlinarith
  have hmem (z : ℝ) : z ∈ Set.Icc (x-r) (x+r) ↔ |z-x| ≤ r := by
    rw [Set.mem_Icc,abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (x-r) (x+r)).Nonempty from ⟨x,(hmem x).mpr (by simpa using hr)⟩)
    p.continuous.abs.continuousOn
  have hle (z : ℝ) (hz : |z-x| ≤ r) : |p.eval z| ≤ |p.eval m| := hmax ((hmem z).mpr hz)
  have hd (a b : ℝ) (ha : |a-x| ≤ r) (hb : |b-x| ≤ r) :
      |p.eval b-p.eval a| * R ≤ 2*C*|p.eval m| * |b-a| := by
    obtain ⟨c,hh,he⟩ := mean p a b x r ha hb
    have h₁ := hs p c (R/2) (by positivity) (h.shrink (by linarith))
    have h₂ : |p.derivative.eval c| * R ≤ 2*C*|p.eval m| := by
      linarith [mul_le_mul_of_nonneg_left (hle c hh) hc]
    rw [he,abs_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  intro a b ha hb
  have hma : |p.eval m| ≤ 2*|p.eval a| := by
    have hm' := (hmem m).mp hm
    have h₁ : |m-a| ≤ 2*r := by linarith [abs_sub_le m x a,abs_sub_comm x a]
    have h₂ := (hd a m ha hm').trans
      (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*C*|p.eval m| by positivity))
    apply le_of_mul_le_mul_right _ hR
    linarith [mul_le_mul_of_nonneg_right hsmall (abs_nonneg (p.eval m)),
      mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub (p.eval m) (p.eval a)) hR.le]
  refine ⟨(hle b hb).trans hma,(hd a b ha hb).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hma hc]


/-- Along one of the two directions the value decreases in absolute value.
The mean value in that direction is bounded by the central value over r. -/
theorem small_slope {n : ℕ} {p : Polynomial ℝ} {x R r : ℝ}
    (hp : p ≠ 0) (hd : p.derivative ≠ 0)
    (h : Clear (n+1) p x R) (hr : 0 < r) (hrR : r ≤ R) :
    ∃ c : ℝ, |c-x| ≤ r ∧ |p.derivative.eval c| * r ≤ |p.eval x| := by
  have hx : |x-x| ≤ r := by simp [hr.le]
  have hx' := hx.trans hrR
  have h' := h
  rw [Clear] at h'
  have hnx := h.free hp hx'
  have hnd := h'.2.free hd hx'
  obtain ⟨y,hy,hs⟩ : ∃ y : ℝ, |y-x| = r ∧ p.eval x * p.derivative.eval x * (y-x) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hnx hnd) with hn|hn
    · exact ⟨x+r,by simp [abs_of_pos hr],by simpa using mul_neg_of_neg_of_pos hn hr⟩
    · exact ⟨x-r,by simp [abs_of_pos hr],by simpa using mul_neg_of_pos_of_neg hn (neg_neg_of_pos hr)⟩
  obtain ⟨c,hc,he⟩ := mean p x y x r hx hy.le
  have hsy := same_sign h hp hx' (hy.le.trans hrR)
  have hsc := same_sign h'.2 hd hx' (hc.trans hrR)
  have hl : p.eval x * (p.eval y - p.eval x) < 0 := by
    apply neg_of_mul_neg_left _ (sq_nonneg (p.derivative.eval x))
    rw [he]
    convert mul_neg_of_neg_of_pos hs hsc using 1
    ring
  refine ⟨c,hc,?_⟩
  rw [← hy,← abs_mul,← he]
  rcases mul_pos_iff.mp hsy with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [abs_of_pos hx,abs_le]
    obtain ⟨_,hn⟩ := (mul_neg_iff.mp hl).resolve_right (by simp [hx.not_gt])
    constructor <;> linarith
  · rw [abs_of_neg hx,abs_le]
    obtain ⟨_,hn⟩ := (mul_neg_iff.mp hl).resolve_left (by simp [hx.not_gt])
    constructor <;> linarith

theorem slope (n : ℕ) : SlopeBound n (16^n) := by
  induction n with
  | zero =>
    intro p x R _ h
    rw [Clear] at h
    simp [h]
  | succ n ih =>
    intro p x R hR h
    by_cases hd : p.derivative = 0
    · simp [hd]
    have hp : p ≠ 0 := fun he => hd (by simp [he])
    let C : ℝ := 16^n
    have hc : 1 ≤ C := one_le_pow₀ (by norm_num)
    let r := R/(8*C)
    have hr : 0 < r := by unfold r C; positivity
    have he : 8*C*r = R := mul_div_cancel₀ R (by positivity : 8*C ≠ 0)
    obtain ⟨c,hc',hh⟩ := small_slope hp hd h hr (by nlinarith)
    rw [Clear] at h
    have hb := (variation ih hc hR hr.le he.le h.2 c x hc' (by simp [hr.le])).1
    rw [pow_succ']
    change _ ≤ 16*C*_
    calc
      _ = 8*C*(|p.derivative.eval x| * r) := by rw [← he]; ring
      _ ≤ 8*C*(2*|p.eval x|) := mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_right hb hr.le]) (by positivity)
      _ = _ := by ring

/-- With scale F, the true Newton step squares the relative error.
Only the derivative chain is required to be clear. -/
theorem newton_error (p : Polynomial ℝ) (n : ℕ) (x z F : ℝ)
    (he : p.eval x = 0) (hd : p.derivative ≠ 0)
    (h : Clear n p.derivative x (16 * 16^n * F)) (hF : 0 < F) (hz : |z-x| ≤ F) :
    p.derivative.eval z ≠ 0 ∧
    |z - p.eval z / p.derivative.eval z - x| * (2*F) ≤ |z-x|^2 := by
  let C : ℝ := 16^n
  have hc : 1 ≤ C := one_le_pow₀ (by norm_num)
  have h₁ : 0 < C := by linarith
  have hz' : p.derivative.eval z ≠ 0 :=
    h.free hd (show |z-x| ≤ 16*C*F by nlinarith)
  refine ⟨hz',?_⟩
  obtain ⟨c,hh,hm⟩ := mean p x z x |z-x| (by simp) le_rfl
  rw [he,sub_zero] at hm
  have hv := (variation (slope n) hc (by positivity) hF.le
    (by change 8*C*F ≤ 16*C*F; nlinarith) h z c hz (hh.trans hz)).2
  have h₂ : |c-z| ≤ 2*|z-x| := by linarith [abs_sub_le c x z,abs_sub_comm x z]
  have h₃ : |p.derivative.eval c - p.derivative.eval z| * (16*C*F) ≤
      4*C*|p.derivative.eval z| * (2*|z-x|) :=
    hv.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ : |p.derivative.eval c - p.derivative.eval z| * (2*F) ≤
      |p.derivative.eval z| * |z-x| := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*C by positivity)
    linarith
  have hi : z - p.eval z / p.derivative.eval z - x =
      (p.derivative.eval z - p.derivative.eval c) * (z-x) / p.derivative.eval z := by
    rw [hm]
    field_simp
    ring
  rw [hi,abs_div,abs_mul,abs_sub_comm (p.derivative.eval z),div_mul_eq_mul_div]
  apply (div_le_iff₀ (abs_pos.mpr hz')).mpr
  linarith [mul_le_mul_of_nonneg_right h₄ (abs_nonneg (z-x))]

def safeDiv (a b : ℤ) : ℤ := a / max 1 b

theorem div_error (a b : ℤ) (hb : 0 < b) :
    |(a:ℝ)/b - (safeDiv a b : ℝ)| ≤ 1 := by
  have hl : (a/b : ℤ) * b ≤ a := Int.ediv_mul_le _ hb.ne'
  have hu := (Int.ediv_le_iff_le_mul hb).mp (le_refl (a/b))
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [safeDiv,max_eq_right (show 1 ≤ b by omega),abs_le]
  have hl' : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b :=
    (le_div_iff₀ hb').mpr (by exact_mod_cast hl)
  have hu' : (a:ℝ)/b < ((a/b:ℤ):ℝ)+1 := by
    rw [div_lt_iff₀ hb',add_mul,one_mul]
    exact_mod_cast hu
  constructor <;> linarith

def clip (B z : ℤ) : ℤ := max (-B) (min B z)

theorem clip_bound (B z : ℤ) (hB : 0 ≤ B) : |clip B z| ≤ B := by
  rw [clip,abs_le]
  omega

theorem clip_nearer (B z : ℤ) (x : ℝ) (hb : |x| ≤ B) :
    |(clip B z:ℝ)-x| ≤ |(z:ℝ)-x| := by
  rw [clip,Int.cast_max,Int.cast_min,Int.cast_neg,abs_le]
  rw [abs_le] at hb
  have h₁ := le_abs_self ((z:ℝ)-x)
  have h₂ := neg_le_abs ((z:ℝ)-x)
  rcases hb with ⟨hl,hu⟩
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

/-- A bound n means that only coefficients at indices below n are read. -/
abbrev Coeff := ℕ → ℤ

noncomputable def dense (n : ℕ) (a : Coeff) : Polynomial ℝ :=
  ∑ i ∈ Finset.range n, C (a i : ℝ) * X ^ i

def valueAt (n : ℕ) (a : Coeff) (z : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, a i * z^i

def diff (a : Coeff) : Coeff := fun i => a (i+1) * (i+1 : ℤ)

theorem dense_coeff (n : ℕ) (a : Coeff) (i : ℕ) :
    (dense n a).coeff i = if i < n then (a i : ℝ) else 0 := by
  simp [dense]

theorem diff_dense (n : ℕ) (a : Coeff) :
    dense n (diff a) = (dense (n+1) a).derivative := by
  ext i
  rw [dense_coeff,coeff_derivative,dense_coeff]
  simp [diff,ite_mul]

theorem value_eval (n : ℕ) (a : Coeff) (z : ℤ) :
    (valueAt n a z : ℝ) = (dense n a).eval (z:ℝ) := by
  simp [dense,valueAt,eval_finsetSum]

def box (n : ℕ) (a : Coeff) : ℤ := 2 + ∑ i ∈ Finset.range n, (a i)^2

theorem box_pos (n : ℕ) (a : Coeff) : 0 < box n a := by
  unfold box
  positivity

theorem box_coeff (n : ℕ) (a : Coeff) (i : ℕ) :
    |(dense n a).coeff i| + 1 ≤ (box n a : ℝ) := by
  rw [dense_coeff]
  split
  · next hi =>
    have h := Finset.single_le_sum (f := fun i => (a i)^2)
      (fun i _ => sq_nonneg (a i)) (Finset.mem_range.mpr hi)
    have h₁ : |a i| + 1 ≤ box n a := by
      unfold box
      nlinarith [sq_abs (a i),sq_nonneg (|a i| - 1)]
    exact_mod_cast h₁
  · have h₁ : 1 ≤ box n a := box_pos n a
    rw [abs_zero,zero_add]
    exact_mod_cast h₁

theorem root_bound (n : ℕ) (a : Coeff) (hp : dense n a ≠ 0)
    (B : ℤ) (hB : 0 < B) (hm : ∀ i : ℕ, |(dense n a).coeff i| + 1 ≤ (B:ℝ))
    (x : ℝ) (he : (dense n a).eval x = 0) : |x| ≤ (B : ℝ) := by
  have h := IsRoot.norm_lt_cauchyBound hp (a := x) he
  have hl : 1 ≤ ‖(dense n a).leadingCoeff‖₊ := by
    have hn := leadingCoeff_ne_zero.mpr hp
    rw [leadingCoeff,dense_coeff] at hn ⊢
    rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,NNReal.coe_one]
    split at hn
    · next hi =>
      rw [ite_eq_left hi]
      norm_cast at hn ⊢
      exact Int.add_one_le_iff.mpr (abs_pos.mpr hn)
    · exact (hn rfl).elim
  have hu : (dense n a).cauchyBound ≤ B.natAbs := by
    unfold cauchyBound
    have hb : 1 ≤ (B.natAbs : NNReal) := by
      exact_mod_cast (show 1 ≤ B.natAbs by have := hB; omega)
    apply (le_tsub_iff_right hb).mp
    apply le_trans (div_le_self (by positivity) hl)
    apply Finset.sup_le
    intro i _
    apply (le_tsub_iff_right hb).mpr
    rw [← NNReal.coe_le_coe,NNReal.coe_add,coe_nnNorm,Real.norm_eq_abs,NNReal.coe_one,
      NNReal.coe_natCast]
    have hh : (B.natAbs : ℤ) = B := by
      rw [Int.natCast_natAbs,abs_of_pos hB]
    rw [← Int.cast_natCast,hh]
    exact hm i
  have hx := (NNReal.coe_le_coe.mpr (h.le.trans hu))
  rw [coe_nnNorm,Real.norm_eq_abs,NNReal.coe_natCast] at hx
  simpa [← Int.cast_natCast (R := ℝ) B.natAbs,Int.natCast_natAbs,
    abs_of_pos hB] using hx

theorem root_box (n : ℕ) (a : Coeff) (hp : dense n a ≠ 0)
    (x : ℝ) (he : (dense n a).eval x = 0) : |x| ≤ (box n a : ℝ) :=
  root_bound n a hp _ (box_pos _ _) (box_coeff n a) x he

/-- Squaring the derivative makes the denominator positive on every good
trajectory. A divisor of one and clipping keep *all* other starts bounded. -/
def step (n : ℕ) (a : Coeff) (z : ℤ) : ℤ :=
  let y := valueAt (n+1) a z
  let b := valueAt n (diff a) z
  clip (box (n+1) a) (z - safeDiv (y*b) (b*b))

theorem step_bound (n : ℕ) (a : Coeff) (z : ℤ) :
    |step n a z| ≤ box (n+1) a := clip_bound _ _ (box_pos _ _).le

theorem step_error (n : ℕ) (a : Coeff) (x F : ℝ) (z : ℤ)
    (he : (dense (n+1) a).eval x = 0)
    (hd : dense n (diff a) ≠ 0)
    (h : Clear n (dense n (diff a)) x (16 * 16^n * F))
    (hF : 0 < F) (hz : |(z:ℝ)-x| ≤ F) :
    (|(step n a z:ℝ)-x| - 1) * (2*F) ≤ |(z:ℝ)-x|^2 := by
  have hp : dense (n+1) a ≠ 0 := by
    intro h₁
    apply hd
    simp [diff_dense,h₁]
  have hb := root_box _ _ hp _ he
  let y := valueAt (n+1) a z
  let b := valueAt n (diff a) z
  have h₁ := newton_error (dense (n+1) a) n x z F he ((diff_dense n a) ▸ hd)
    ((diff_dense n a) ▸ h) hF hz
  rw [← diff_dense,← value_eval,← value_eval] at h₁
  change (b:ℝ) ≠ 0 ∧ |(z:ℝ) - y / (b:ℝ) - x| * (2*F) ≤ _ at h₁
  have hne : b ≠ 0 := by exact_mod_cast h₁.1
  have hr := div_error (y*b) (b*b) (mul_self_pos.mpr hne)
  rw [Int.cast_mul,Int.cast_mul,mul_div_mul_right _ _ h₁.1] at hr
  have hn := clip_nearer _ (z - safeDiv (y*b) (b*b)) _ hb
  rw [Int.cast_sub] at hn
  have hh : |(step n a z:ℝ)-x| ≤ |(z:ℝ)-y/(b:ℝ)-x| + 1 := by
    apply hn.trans
    rw [show (z:ℝ) - (safeDiv (y*b) (b*b):ℝ) - x =
      ((z:ℝ)-y/(b:ℝ)-x) + ((y:ℝ)/b-(safeDiv (y*b) (b*b):ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hr)
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hh) (by positivity)) h₁.2

def iterate (n : ℕ) (a : Coeff) (z : ℤ) : ℕ → ℤ
  | 0 => clip (box (n+1) a) z
  | k+1 => step n a (iterate n a z k)

theorem iterate_bound (n : ℕ) (a : Coeff) (z : ℤ) (k : ℕ) :
    |iterate n a z k| ≤ box (n+1) a := by
  cases k with
  | zero => exact clip_bound _ _ (box_pos _ _).le
  | succ => exact step_bound _ _ _

/-- If the rounding term is relevant, the new error is at most two.
Otherwise the double-exponential bound applies. -/
theorem improve (F D e u : ℝ) (hF : 2 ≤ F) (_hD : 1 ≤ D) (he : 0 ≤ e)
    (he' : e ≤ max 2 (F/D)) (hu : (u-1)*(2*F) ≤ e^2) :
    u ≤ max 2 (F/(D*D)) := by
  have hf : 0 < F := by linarith
  rcases le_max_iff.mp he' with h|h
  · exact le_max_of_le_left (le_of_mul_le_mul_right
      (by nlinarith) (show 0 < 2*F by positivity))
  · have h₁ : e^2 ≤ (F/(D*D))*F := by
      rw [show F/(D*D)*F = (F/D)^2 by rw [div_mul_eq_mul_div,div_pow]; ring]
      gcongr
    let v := F/(D*D)
    have h₂ : (u-1)*2 ≤ v := le_of_mul_le_mul_right (by
      rw [mul_assoc]; exact hu.trans h₁) hf
    change u ≤ max 2 v
    linarith [le_max_left (2:ℝ) v,le_max_right (2:ℝ) v]

theorem iterate_error (n : ℕ) (a : Coeff) (x F : ℝ) (z : ℤ)
    (he : (dense (n+1) a).eval x = 0)
    (hd : dense n (diff a) ≠ 0)
    (h : Clear n (dense n (diff a)) x (16 * 16^n * F))
    (hF : 2 ≤ F) (hz : |(z:ℝ)-x| ≤ F/2) (k : ℕ) :
    |(iterate n a z k:ℝ)-x| ≤ max 2 (F/2^(2^k)) := by
  induction k with
  | zero =>
    have hp : dense (n+1) a ≠ 0 := by
      intro h₁
      exact hd (by simp [diff_dense,h₁])
    rw [iterate,pow_zero,pow_one]
    exact le_max_of_le_right ((clip_nearer _ z x (root_box _ _ hp _ he)).trans hz)
  | succ k ih =>
    have hD : (1:ℝ) ≤ 2^(2^k) := one_le_pow₀ (by norm_num)
    have hf : 0 < F := by linarith
    have hh := step_error n a x F (iterate n a z k) he hd h hf
      (ih.trans (max_le hF (div_le_self hf.le hD)))
    rw [iterate,pow_succ,mul_two,pow_add]
    exact improve F _ _ _ hF hD (abs_nonneg _) ih hh

def clock (B : ℤ) : ℕ := (intBits B).length.size

theorem clock_bound (B : ℤ) : (B:ℝ) ≤ 2^(2^clock B) := by
  have h₁ : B.natAbs < 2^(intBits B).length := by
    rw [← Nat.size_le,length_intBits]
    omega
  have h₂ : (intBits B).length ≤ 2^clock B :=
    (Nat.size_le.mp (le_refl (intBits B).length.size)).le
  have h₃ := h₁.le.trans (Nat.pow_le_pow_right (by decide) h₂)
  apply (show (B:ℝ) ≤ |(B:ℝ)| from le_abs_self _).trans
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact_mod_cast h₃

def refineRoot (n : ℕ) (a : Coeff) (z : ℤ) :=
  iterate n a z (clock (box (n+1) a))

theorem refine_hits (n : ℕ) (a : Coeff) (x F : ℝ) (z : ℤ)
    (he : (dense (n+1) a).eval x = 0)
    (hd : dense n (diff a) ≠ 0)
    (h : Clear n (dense n (diff a)) x (16 * 16^n * F))
    (hF : 2 ≤ F) (hB : F ≤ box (n+1) a) (hz : |(z:ℝ)-x| ≤ F/2) :
    |(refineRoot n a z:ℝ)-x| ≤ 2 := by
  apply (iterate_error n a x F z he hd h hF hz _).trans
  exact max_le le_rfl ((div_le_one (by positivity)).mpr (hB.trans (clock_bound _))
    |>.trans (by norm_num))

/-! ### Starting scales from the integer polynomial translated to a center -/

def translate (n : ℕ) (a : Coeff) (c : ℤ) : Coeff :=
  fun j => ∑ i ∈ Finset.range n, a i * c^(i-j) * i.choose j

theorem translate_dense (n : ℕ) (a : Coeff) (c : ℤ) :
    dense n (translate n a c) = (dense n a).comp (X + C (c:ℝ)) := by
  unfold dense translate
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm,Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl : i+1 ≤ n := Finset.mem_range.mp hi
  rw [mul_comp,C_comp,pow_comp,X_comp,add_pow,Finset.mul_sum]
  rw [← Finset.sum_range_add_sum_Ico _ hl]
  have hz : ∑ j ∈ Finset.Ico (i+1) n,
      C ((a i:ℝ) * (c:ℝ)^(i-j) * i.choose j) * X^j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hj).1]
  rw [hz,add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,map_natCast,map_pow]
  ring

theorem translate_root (n : ℕ) (a : Coeff) (c : ℤ) (x : ℝ)
    (he : (dense n a).eval x = 0) :
    (dense n (translate n a c)).eval (x-c) = 0 := by
  rw [translate_dense,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,he]

theorem translate_ne (n : ℕ) (a : Coeff) (c : ℤ) (hp : dense n a ≠ 0) :
    dense n (translate n a c) ≠ 0 := by
  rw [translate_dense,← taylor_apply]
  exact fun h => hp (by simpa using congrArg (taylor (-(c:ℝ))) h)

/-- Two distinct monomials at a nonzero root have magnitudes within a
factor n. This is a finite triangle-inequality argument. -/
theorem comparable (n : ℕ) (f : ℕ → ℝ)
    (hs : ∑ i ∈ Finset.range n, f i = 0)
    (hn : ∃ i ∈ Finset.range n, f i ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j < n ∧ f i ≠ 0 ∧ f j ≠ 0 ∧
      |f i| ≤ n * |f j| ∧ |f j| ≤ n * |f i| := by
  obtain ⟨z,hz,hz'⟩ := hn
  let s := Finset.range n
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => |f i|) ⟨z,hz⟩
  have hpos : 0 < |f i| := (abs_pos.mpr hz').trans_le (hmax z hz)
  have hsum : ∑ j ∈ s.erase i, f j = -f i := by
    have h := s.sum_erase_add f hi
    change ∑ i ∈ s, f i = 0 at hs
    linarith
  have htri : |f i| ≤ ∑ j ∈ s.erase i, |f j| := by
    simpa only [hsum,abs_neg] using Finset.abs_sum_le_sum_abs f (s.erase i)
  have hne : (s.erase i).Nonempty := by
    by_contra! hz
    rw [hz,Finset.sum_empty] at htri
    exact hpos.not_ge htri
  obtain ⟨j,hj,hjmax⟩ := (s.erase i).exists_max_image (fun j => |f j|) hne
  have h₁ : |f i| ≤ n * |f j| := by
    have hcard : (s.erase i).card ≤ n :=
      (Finset.card_erase_le).trans (Finset.card_range n).le
    calc
      _ ≤ ∑ k ∈ s.erase i, |f k| := htri
      _ ≤ ∑ _ ∈ s.erase i, |f j| := Finset.sum_le_sum hjmax
      _ = ((s.erase i).card:ℝ)*|f j| := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (abs_nonneg _)
  obtain ⟨hne',hj'⟩ := Finset.mem_erase.mp hj
  have hi' : i < n := Finset.mem_range.mp hi
  have hj'' : j < n := Finset.mem_range.mp hj'
  have h₂ : |f j| ≤ n * |f i| := (hmax j hj').trans
    (le_mul_of_one_le_left hpos.le (by exact_mod_cast (show 1 ≤ n by omega)))
  have hj₀ : f j ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at h₁
    exact hpos.not_ge h₁
  rcases lt_or_gt_of_ne hne' with h|h
  · exact ⟨j,i,h,hi',hj₀,abs_pos.mp hpos,h₂,h₁⟩
  · exact ⟨i,j,h,hj'',abs_pos.mp hpos,hj₀,h₁,h₂⟩

theorem balance (n : ℕ) (a : Coeff) (x : ℝ) (hx : x ≠ 0)
    (hp : dense n a ≠ 0) (he : (dense n a).eval x = 0) :
    ∃ i j : ℕ, i < j ∧ j < n ∧ a j ≠ 0 ∧
      |(a i:ℝ)| ≤ n * |(a j:ℝ)| * |x|^(j-i) ∧
      |(a j:ℝ)| * |x|^(j-i) ≤ n * |(a i:ℝ)| := by
  let f (i : ℕ) := (a i:ℝ)*x^i
  have hs : ∑ i ∈ Finset.range n, f i = 0 := by
    simpa [f,dense,eval_finsetSum] using he
  have hn : ∃ i ∈ Finset.range n, f i ≠ 0 := by
    by_contra! h
    apply hp
    unfold dense
    refine Finset.sum_eq_zero fun i hi => ?_
    have hz : (a i:ℝ) = 0 := (mul_eq_zero.mp (h i hi)).resolve_right (pow_ne_zero _ hx)
    simp [hz]
  obtain ⟨i,j,hij,hj,_,hj',h₁,h₂⟩ := comparable n f hs hn
  refine ⟨i,j,hij,hj,fun hz => hj' (by simp [f,hz]),?_⟩
  have hr : |x|^j = |x|^(j-i) * |x|^i := by rw [← pow_add,Nat.sub_add_cancel hij.le]
  simp only [f,abs_mul,abs_pow,hr] at h₁ h₂
  have hpos := pow_pos (abs_pos.mpr hx) i
  constructor <;> apply le_of_mul_le_mul_right _ hpos <;> linarith

/-- A fixed-degree quotient of the word length, not an integer kth-root
oracle. Only the scale to within a bounded factor is needed. -/
def scale (k : ℕ) (q : ℤ) : ℤ := 2 ^ ((intBits q).length / k)

theorem scale_bounds (k : ℕ) (q : ℤ) (hk : 0 < k) (hq : 0 ≤ q) :
    1 ≤ scale k q ∧ scale k q ^ k ≤ 4*(q+1) ∧ q+1 ≤ (2*scale k q)^k := by
  let w := (intBits q).length
  have hlen : q.natAbs.size ≤ w := by unfold w; rw [length_intBits]; omega
  have hu : 2^w ≤ 4*(q.natAbs+1) := by
    unfold w
    rw [length_intBits]
    by_cases hv : q.natAbs.size = 0
    · simp [hv]
    rw [max_eq_right (by omega : 1 ≤ q.natAbs.size)]
    have h := Nat.lt_size.mp (show q.natAbs.size-1 < q.natAbs.size by omega)
    rw [show 1+q.natAbs.size = q.natAbs.size-1+2 by omega,pow_add]
    omega
  have hl : q.natAbs+1 ≤ 2^w := Nat.size_le.mp hlen
  unfold scale
  refine ⟨one_le_pow₀ (by decide),?_,?_⟩
  · rw [← pow_mul]
    have h := (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (Nat.div_mul_le_self w k)).trans hu
    have hh : (2:ℤ)^(w/k*k) ≤ 4*((q.natAbs:ℤ)+1) := by exact_mod_cast h
    rw [Int.natAbs_of_nonneg hq] at hh
    exact hh
  · rw [← pow_succ',← pow_mul]
    have h := hl.trans (Nat.pow_le_pow_right (by decide)
      (show w ≤ (w/k+1)*k by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ w hk).le))
    have hh : (q.natAbs:ℤ)+1 ≤ (2:ℤ)^((w/k+1)*k) := by exact_mod_cast h
    rw [Int.natAbs_of_nonneg hq] at hh
    exact hh

theorem ratio (A B : ℤ) (hA : 0 ≤ A) (hB : 0 < B) :
    0 ≤ safeDiv A B ∧ (safeDiv A B:ℝ)*B ≤ A ∧
      (A:ℝ) ≤ ((safeDiv A B:ℝ)+1)*B := by
  rw [safeDiv,max_eq_right (show 1 ≤ B by omega)]
  refine ⟨Int.ediv_nonneg hA hB.le,?_,?_⟩
  · exact_mod_cast Int.ediv_mul_le A hB.ne'
  · rw [add_mul,one_mul]
    exact_mod_cast ((Int.ediv_le_iff_le_mul hB).mp (le_refl (A/B))).le

theorem unpower (k : ℕ) (u v C : ℝ) (hk : 0 < k) (hC : 1 ≤ C) (hv : 0 ≤ v)
    (h : u^k ≤ C * v^k) : u ≤ C * v := by
  have h₁ : C ≤ C^k := by simpa using pow_le_pow_right₀ hC hk
  by_contra! hu
  have hh := pow_lt_pow_left₀ hu (mul_nonneg (by linarith) hv) hk.ne'
  rw [mul_pow] at hh
  exact hh.not_ge (h.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))

theorem locate_scale (k N : ℕ) (A B : ℤ) (r : ℝ) (hk : 0 < k) (hn : 1 ≤ N)
    (hA : 0 ≤ A) (hB : 0 < B) (hr : 1 ≤ r)
    (hu : (A:ℝ) ≤ N * (B:ℝ) * r^k) (hl : (B:ℝ) * r^k ≤ N * (A:ℝ)) :
    let w := scale k (safeDiv A B)
    0 < (w:ℝ) ∧ (w:ℝ) ≤ 8*N*r ∧ r ≤ 2*N*(w:ℝ) := by
  let q := safeDiv A B
  let w := scale k q
  obtain ⟨hq,hqa,hqb⟩ := ratio A B hA hB
  obtain ⟨hw,hw₁,hw₂⟩ := scale_bounds k q hk hq
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hw' : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have h₁ : (w:ℝ)^k ≤ 4*((q:ℝ)+1) := by exact_mod_cast hw₁
  have h₂ : (q:ℝ)+1 ≤ (2*(w:ℝ))^k := by exact_mod_cast hw₂
  refine ⟨hw',?_,?_⟩
  · have hh : (q:ℝ) ≤ N*r^k := by
      apply le_of_mul_le_mul_right _ hb
      change (q:ℝ)*B ≤ _ at hqa
      linarith
    have hh' : 1 ≤ (N:ℝ)*r^k := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hr)
    exact unpower k w r (8*N) hk (by linarith) (by linarith) (by linarith)
  · have hh : r^k ≤ N * ((q:ℝ)+1) := by
      apply le_of_mul_le_mul_right _ hb
      change _ ≤ ((q:ℝ)+1)*B at hqb
      linarith [mul_le_mul_of_nonneg_left hqb (show 0 ≤ (N:ℝ) by positivity)]
    have := unpower k r (2*w) N hk hN (by positivity)
      (hh.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    change r ≤ 2*N*(w:ℝ)
    linarith

def mesh (N : ℕ) := 32*N

/-- Four probes per factor of two suffice. The resulting list is fixed
by the degree and can be unrolled in the binary-stack program. -/
def multipliers : ℕ → List ℕ
  | 0 => [5,6,7,8]
  | k+1 => [5,6,7,8] ++ (multipliers k).map (2 * ·)

def sampleDepth (N : ℕ) := (8*N*N-1).size

theorem multipliers_length (k : ℕ) : (multipliers k).length = 4*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [multipliers,List.length_append,List.length_map,ih]
    change 4 + 4*(k+1) = _
    omega

theorem multipliers_hit (k : ℕ) (y : ℝ) (hl : 4 ≤ y) (hu : y ≤ 8*2^k) :
    ∃ m ∈ multipliers k, y ≤ m ∧ (m:ℝ) ≤ 5*y/4 := by
  have base (x : ℝ) (h₁ : 4 ≤ x) (h₂ : x ≤ 8) :
      ∃ m ∈ ([5,6,7,8] : List ℕ), x ≤ m ∧ (m:ℝ) ≤ 5*x/4 := by
    by_cases h₅ : x ≤ 5
    · refine ⟨5,by simp,?_⟩
      push_cast
      constructor <;> linarith
    by_cases h₆ : x ≤ 6
    · refine ⟨6,by simp,?_⟩
      push_cast
      constructor <;> linarith
    by_cases h₇ : x ≤ 7
    · refine ⟨7,by simp,?_⟩
      push_cast
      constructor <;> linarith
    refine ⟨8,by simp,?_⟩
    push_cast
    constructor <;> linarith
  induction k generalizing y with
  | zero => exact base y hl (by simpa using hu)
  | succ k ih =>
    rw [multipliers]
    by_cases h : y ≤ 8
    · obtain ⟨m,hm,hh⟩ := base y hl h
      exact ⟨m,List.mem_append_left _ hm,hh⟩
    rw [pow_succ] at hu
    obtain ⟨m,hm,h₁,h₂⟩ := ih (y/2) (by linarith) (by linarith)
    refine ⟨2*m,List.mem_append_right _ (List.mem_map.mpr ⟨m,hm,rfl⟩),?_⟩
    push_cast
    constructor <;> linarith

def sample (N : ℕ) (w : ℤ) (m : ℕ) : ℤ :=
  1 + safeDiv (m*w) (mesh N)

theorem sample_hit (N : ℕ) (w : ℤ) (r : ℝ) (hn : 1 ≤ N) (hr : 4 < r)
    (hw : 0 < (w:ℝ)) (hu : (w:ℝ) ≤ 8*N*r) (hl : r ≤ 2*N*(w:ℝ)) :
    ∃ m ∈ multipliers (sampleDepth N),
      r ≤ (sample N w m:ℝ) ∧ (sample N w m:ℝ) ≤ 3*r/2 := by
  have hL : 0 < mesh N := by unfold mesh; omega
  have hL' : 0 < (mesh N:ℝ) := by exact_mod_cast hL
  let y := r*mesh N/w
  have hy : 4 ≤ y := by
    apply (le_div_iff₀ hw).mpr
    unfold mesh
    push_cast
    linarith
  have hk : 8*N*N ≤ 2^sampleDepth N := by
    have : 8*N*N-1 < 2^sampleDepth N := Nat.size_le.mp le_rfl
    omega
  have hk' : 8*(N:ℝ)*N ≤ 2^sampleDepth N := by exact_mod_cast hk
  have hy' : y ≤ 8*2^sampleDepth N := by
    apply (div_le_iff₀ hw).mpr
    unfold mesh
    push_cast
    linarith [mul_le_mul_of_nonneg_right hk' hw.le,
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) N)]
  obtain ⟨m,hm,hm₁,hm₂⟩ := multipliers_hit _ y hy hy'
  have hv := (div_le_iff₀ hw).mp hm₁
  have hv' : (m:ℝ)*w ≤ 5*(r*mesh N)/4 := by
    apply (le_div_iff₀ hw).mp
    convert hm₂ using 1
    unfold y
    ring
  refine ⟨m,hm,?_⟩
  have hwZ : 0 < w := by exact_mod_cast hw
  obtain ⟨_,h₁,h₂⟩ := ratio (m*w) (mesh N) (by positivity) (by positivity)
  rw [sample,Int.cast_add,Int.cast_one]
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at h₁ h₂
  constructor <;> apply le_of_mul_le_mul_right _ hL'
  · linarith
  · linarith [mul_lt_mul_of_pos_right hr hL']

def powers (n : ℕ) := (List.range n).flatMap fun j =>
  (List.range j).map fun i => (i,j)

def weight (b : Coeff) (ij : ℕ × ℕ) : ℤ :=
  scale (ij.2 - ij.1) (safeDiv |b ij.1| |b ij.2|)

def samples (n : ℕ) (a : Coeff) (c : ℤ) : List ℤ :=
  (powers n).flatMap fun ij =>
    (multipliers (sampleDepth n)).map (sample n (weight (translate n a c) ij))

theorem samples_hit (n : ℕ) (a : Coeff) (c : ℤ) (x : ℝ)
    (hp : dense n a ≠ 0) (he : (dense n a).eval x = 0) (hr : 4 < |x-c|) :
    ∃ u ∈ samples n a c, |x-c| ≤ (u:ℝ) ∧ (u:ℝ) ≤ 3*|x-c|/2 := by
  let b := translate n a c
  obtain ⟨i,j,hij,hj,hb,hu,hl⟩ := balance n b (x-c)
    (abs_pos.mp (by linarith)) (translate_ne _ _ _ hp) (translate_root _ _ _ _ he)
  rw [← Int.cast_abs,← Int.cast_abs] at hu hl
  obtain ⟨hw,hu',hl'⟩ := locate_scale (j-i) n |b i| |b j| |x-c|
    (by omega) (by omega) (abs_nonneg _) (abs_pos.mpr hb) (by linarith) hu hl
  obtain ⟨m,hm,hs⟩ := sample_hit n (weight b (i,j)) _ (by omega) hr hw hu' hl'
  exact ⟨_, List.mem_flatMap.mpr ⟨(i,j),List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨i,List.mem_range.mpr hij,rfl⟩⟩,
      List.mem_map.mpr ⟨m,hm,rfl⟩⟩,hs⟩

/-! ### A bracket of relative width bounded by an absolute constant -/

def probe (n : ℕ) (a : Coeff) (c s u : ℤ) : ℤ :=
  valueAt n a (c + s*u)

def cross (n : ℕ) (a : Coeff) (c s u : ℤ) : ℤ :=
  probe n a c s 3 * probe n a c s u

def Threshold (f : ℤ → ℤ) (r : ℝ) : Prop :=
  ∀ u : ℤ, 3 ≤ u → (u:ℝ) ≤ 3*r/2 → (f u ≤ 0 ↔ r ≤ (u:ℝ))

theorem threshold (n : ℕ) (a : Coeff) (x r : ℝ) (c s : ℤ)
    (he : (dense (n+1) a).eval x = 0) (hd : dense n (diff a) ≠ 0)
    (hr : 4 < r) (hs : |s| = 1) (hx : x = c + s*r)
    (h : Clear n (dense n (diff a)) x (max (r-3) (r/2))) :
    Threshold (cross (n+1) a c s) r := by
  let R := max (r-3) (r/2)
  have hs' : |(s:ℝ)| = 1 := by exact_mod_cast hs
  have hm (v : ℤ) (hv : 3 ≤ v) (hv' : (v:ℝ) ≤ 3*r/2) :
      ∃ y : ℝ, |y-x| ≤ R ∧ (probe (n+1) a c s v:ℝ) =
        (dense n (diff a)).eval y * (s:ℝ) * (v-r) := by
    have hv₁ : 3 ≤ (v:ℝ) := by exact_mod_cast hv
    have heq : ((c+s*v:ℤ):ℝ)-x = (s:ℝ)*(v-r) := by rw [hx]; push_cast; ring
    have hmem : |((c+s*v:ℤ):ℝ)-x| ≤ R := by
      rw [heq,abs_mul,hs',one_mul,abs_le]
      unfold R
      constructor <;> linarith [le_max_left (r-3) (r/2),le_max_right (r-3) (r/2)]
    obtain ⟨y,hy,hh⟩ := mean (dense (n+1) a) x (c+s*v:ℤ) x R
      (by rw [sub_self,abs_zero]; exact le_max_of_le_left (by linarith)) hmem
    rw [he,sub_zero,← diff_dense,heq,← mul_assoc] at hh
    exact ⟨y,hy,by rw [probe,value_eval,hh]⟩
  intro u hu hu'
  obtain ⟨y,hy,hy'⟩ := hm 3 le_rfl (by norm_num; linarith)
  obtain ⟨z,hz,hz'⟩ := hm u hu hu'
  have hn := same_sign h hd hy hz
  let v := (dense n (diff a)).eval y * (dense n (diff a)).eval z * (s:ℝ)^2 * (r-3)
  have hsn : (s:ℝ) ≠ 0 := abs_pos.mp (by rw [hs']; norm_num)
  have hv : 0 < v := mul_pos (mul_pos hn (sq_pos_of_ne_zero hsn)) (by linarith)
  have heq : (cross (n+1) a c s u:ℝ) = v*(r-u) := by
    rw [cross,Int.cast_mul,hy',hz']
    unfold v
    norm_num
    ring
  rw [← Int.cast_nonpos (R := ℝ),heq,← mul_zero v,mul_le_mul_iff_right₀ hv,sub_nonpos]

/-- Unsuccessful tests contribute a large fallback. Keeping the least
successful distance also works when there are roots farther along the ray. -/
def trial (B : ℤ) (f : ℤ → ℤ) (z : ℤ) : ℤ :=
  if f (max 3 z) ≤ 0 then max 3 z else B

def first (B : ℤ) (f : ℤ → ℤ) (zs : List ℤ) :=
  zs.foldr (fun z v => min (trial B f z) v) B

theorem first_bounds (B : ℤ) (f : ℤ → ℤ) (zs : List ℤ) (r : ℝ)
    (hr : 4 < r) (hb : r ≤ B) (hf : Threshold f r) :
    r ≤ (first B f zs:ℝ) ∧ ∀ z ∈ zs, (first B f zs:ℝ) ≤ trial B f z := by
  induction zs with
  | nil => exact ⟨hb,by simp⟩
  | cons z zs ih =>
    rw [show first B f (z::zs) = min (trial B f z) (first B f zs) by rfl,Int.cast_min]
    refine ⟨le_min ?_ ih.1,?_⟩
    · unfold trial
      split
      · next h =>
        by_cases he : (max 3 z:ℤ) ≤ (3*r/2:ℝ)
        · exact (hf _ (le_max_left _ _) he).mp h
        · linarith
      · exact hb
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 y hy)

theorem first_hit (B : ℤ) (f : ℤ → ℤ) (zs : List ℤ) (r : ℝ)
    (hr : 4 < r) (hb : r ≤ B) (hf : Threshold f r)
    (hs : ∃ u ∈ zs, r ≤ (u:ℝ) ∧ (u:ℝ) ≤ 3*r/2) :
    r ≤ (first B f zs:ℝ) ∧ (first B f zs:ℝ) ≤ 3*r/2 := by
  obtain ⟨u,hu,hl,h₁⟩ := hs
  have h₃ : 3 ≤ u := by exact_mod_cast (show 3 ≤ (u:ℝ) by linarith)
  obtain ⟨hl',hm⟩ := first_bounds B f zs r hr hb hf
  have hh := hm u hu
  rw [trial,max_eq_right h₃,ite_eq_left ((hf u h₃ h₁).mpr hl)] at hh
  exact ⟨hl',hh.trans h₁⟩

def halve (f : ℤ → ℤ) (b : ℤ × ℤ) : ℤ × ℤ :=
  let m := safeDiv (b.1+b.2) 2
  if f m ≤ 0 then (b.1,m) else (m,b.2)

def bisect (f : ℤ → ℤ) (u : ℤ) : ℕ → ℤ × ℤ
  | 0 => (3,u)
  | k+1 => halve f (bisect f u k)

structure Bracket (r e : ℝ) (b : ℤ × ℤ) : Prop where
  low : 3 ≤ b.1
  high : (b.2:ℝ) ≤ 3*r/2
  left : (b.1:ℝ) ≤ r
  right : r ≤ (b.2:ℝ)
  width : (b.2:ℝ) - b.1 ≤ e + 1

theorem halve_bound (f : ℤ → ℤ) (r e : ℝ) (b : ℤ × ℤ) (hf : Threshold f r)
    (h : Bracket r e b) : Bracket r (e/2) (halve f b) := by
  let m := safeDiv (b.1+b.2) 2
  have ho : b.1 ≤ b.2 := by exact_mod_cast h.left.trans h.right
  have hm : b.1 ≤ m ∧ m ≤ b.2 ∧ 2*m ≤ b.1+b.2 ∧ b.1+b.2 ≤ 2*m+1 := by
    unfold m safeDiv
    norm_num
    omega
  obtain ⟨hl,hu,h₁,h₂⟩ := hm
  have hm' := hf m (h.low.trans hl)
    ((show (m:ℝ) ≤ b.2 by exact_mod_cast hu).trans h.high)
  have h₁' : 2*(m:ℝ) ≤ b.1 + (b.2:ℝ) := by exact_mod_cast h₁
  have h₂' : (b.1:ℝ)+b.2 ≤ 2*(m:ℝ)+1 := by exact_mod_cast h₂
  change Bracket _ _ (if f m ≤ 0 then _ else _)
  split
  · next hh =>
    refine ⟨h.low,(show (m:ℝ) ≤ b.2 by exact_mod_cast hu).trans h.high,h.left,hm'.mp hh,?_⟩
    change (m:ℝ) - b.1 ≤ _
    linarith [h.width]
  · next hh =>
    refine ⟨h.low.trans hl,h.high,(lt_of_not_ge (mt hm'.mpr hh)).le,h.right,?_⟩
    change (b.2:ℝ) - m ≤ _
    linarith [h.width]

theorem bisect_bound (f : ℤ → ℤ) (u : ℤ) (r : ℝ) (hr : 4 < r)
    (hf : Threshold f r) (hu : r ≤ u ∧ (u:ℝ) ≤ 3*r/2) (k : ℕ) :
    Bracket r (2*r/2^k) (bisect f u k) := by
  induction k with
  | zero =>
    rw [bisect,pow_zero,div_one]
    refine ⟨le_rfl,hu.2,?_,hu.1,?_⟩
    · norm_num; linarith
    · norm_num; linarith [hu.2]
  | succ k ih =>
    rw [bisect,pow_succ,show 2*r/(2^k*2)=2*r/2^k/2 by ring]
    exact halve_bound _ _ _ _ hf ih

def fuel (n : ℕ) := 4*n+8

def start (n : ℕ) (a : Coeff) (c s : ℤ) : ℤ :=
  let f := cross (n+1) a c s
  let u := first (box (n+1) a) f (samples (n+1) a c)
  c + s * (bisect f u (fuel n)).1

theorem start_near (n : ℕ) (a : Coeff) (x r : ℝ) (c s : ℤ)
    (hp : dense (n+1) a ≠ 0) (he : (dense (n+1) a).eval x = 0)
    (hd : dense n (diff a) ≠ 0)
    (hr : 4 < r) (hrc : |x-c| = r) (hb : r ≤ box (n+1) a)
    (hs : |s| = 1) (hx : x = c + s*r)
    (h : Clear n (dense n (diff a)) x (max (r-3) (r/2))) :
    |(start n a c s:ℝ)-x| ≤ (r/(32*16^n))/4 + 1 := by
  let f := cross (n+1) a c s
  let u := first (box (n+1) a) f (samples (n+1) a c)
  let b := bisect f u (fuel n)
  have hf := threshold n a x r c s he hd hr hs hx h
  have hh := samples_hit _ _ c _ hp he (by rwa [hrc])
  rw [hrc] at hh
  have hu := first_hit _ _ _ _ hr hb hf hh
  have hq : Bracket r (2*r/2^fuel n) b := bisect_bound f u r hr hf hu _
  have hw : 2*r/2^fuel n = r/(32*16^n)/4 := by
    rw [fuel,pow_add,pow_mul]
    norm_num
    ring
  change |((c+s*b.1:ℤ):ℝ)-x| ≤ _
  rw [Int.cast_add,Int.cast_mul,hx,show (c:ℝ)+s*(b.1:ℝ)-(c+s*r)=(s:ℝ)*(b.1-r) by ring,
    abs_mul,show |(s:ℝ)|=1 by exact_mod_cast hs,one_mul,abs_of_nonpos (sub_nonpos.mpr hq.left)]
  linarith [hq.width,hq.right]

/-! ### The derivative recursion

Each old center survives, along with two short offsets and two starts
and their refined values. The list length depends only on the degree cap.
No test that the input is squarefree or real-rooted is needed. -/

def expand (n : ℕ) (a : Coeff) (c : ℤ) : List ℤ :=
  let l := start n a c (-1)
  let r := start n a c 1
  [c,c-2,c+2,l,r,refineRoot n a l,refineRoot n a r]

def centers : ℕ → Coeff → List ℤ
  | 0, _ => [0]
  | d+1, a => (centers d (diff a)).flatMap (expand (d+1) a)

theorem centers_length (d : ℕ) (a : Coeff) :
    (centers d a).length = 7^d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [centers,List.length_flatMap]
    change ((centers d (diff a)).map (fun _ => 7)).sum = _
    rw [List.map_const',List.sum_replicate,ih,smul_eq_mul,pow_succ]

theorem centers_keep (d : ℕ) (a : Coeff) (c : ℤ)
    (hc : c ∈ centers d (diff a)) : c ∈ centers (d+1) a :=
  List.mem_flatMap.mpr ⟨c,hc,List.mem_cons_self⟩

theorem centers_zero (d : ℕ) (a : Coeff) : 0 ∈ centers d a := by
  induction d generalizing a with
  | zero => exact List.mem_cons_self
  | succ d ih => exact centers_keep d a 0 (ih _)

theorem close_center (n : ℕ) (a : Coeff) (c : ℤ) (x : ℝ) (h : |x-c| ≤ 4) :
    ∃ z ∈ expand n a c, |(z:ℝ)-x| ≤ 2 := by
  rw [abs_le] at h
  rcases le_total x (c:ℝ) with hl|hr
  · refine ⟨c-2,by simp [expand],?_⟩
    rw [Int.cast_sub,Int.cast_ofNat,abs_le]
    constructor <;> linarith [h.1]
  · refine ⟨c+2,by simp [expand],?_⟩
    rw [Int.cast_add,Int.cast_ofNat,abs_le]
    constructor <;> linarith [h.2]

theorem far_center (n : ℕ) (a : Coeff) (c : ℤ) (x r : ℝ)
    (hp : dense (n+1) a ≠ 0) (he : (dense (n+1) a).eval x = 0)
    (hd : dense n (diff a) ≠ 0) (hr : 4 < r) (hrc : |x-c| = r)
    (hb : r ≤ box (n+1) a) (h : Clear n (dense n (diff a)) x (max (r-3) (r/2))) :
    ∃ z ∈ expand n a c, |(z:ℝ)-x| ≤ 2 := by
  obtain ⟨s,hs,hx⟩ : ∃ s : ℤ, (s = -1 ∨ s = 1) ∧ x = c + s*r := by
    rcases (abs_eq (by linarith : 0 ≤ r)).mp hrc with hl|hl
    · exact ⟨1,Or.inr rfl,by push_cast; linarith⟩
    · exact ⟨-1,Or.inl rfl,by push_cast; linarith⟩
  have hs' : |s| = 1 := by rcases hs with h|h <;> simp [h]
  let F : ℝ := r/(32*16^n)
  have hz : |(start n a c s:ℝ)-x| ≤ F/4 + 1 :=
    start_near n a x r c s hp he hd hr hrc hb hs' hx h
  by_cases hF : 4 ≤ F
  · refine ⟨refineRoot n a (start n a c s),?_,?_⟩
    · rcases hs with hs|hs <;> simp [expand,hs]
    have heq : 16*16^n*F = r/2 := by unfold F; field_simp; ring
    have hle : F ≤ r := div_le_self (by linarith)
      (by linarith [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := n)])
    apply refine_hits n a x F _ he hd _ (by linarith) (hle.trans hb) (by linarith)
    rw [heq]
    exact h.shrink (by simp)
  · refine ⟨start n a c s,?_,by linarith⟩
    rcases hs with hs|hs <;> simp [expand,hs]

theorem nonconstant {n : ℕ} {a : Coeff} {x : ℝ}
    (hp : dense (n+1) a ≠ 0) (he : (dense (n+1) a).eval x = 0) :
    dense n (diff a) ≠ 0 := by
  rw [diff_dense]
  intro h
  have hh := eq_C_of_derivative_eq_zero h
  rw [hh,eval_C] at he
  exact hp (hh.trans (by rw [he,map_zero]))

/-- The second conjunct is needed for all derivatives, including the ones
without a real root. It is proved together with coverage, never assumed. -/
theorem centers_spec (d : ℕ) (a : Coeff) :
    (∀ x : ℝ, dense (d+1) a ≠ 0 → (dense (d+1) a).eval x = 0 →
      ∃ z ∈ centers d a, |(z:ℝ)-x| ≤ 2) ∧
    (∀ x R : ℝ, (∀ c ∈ centers d a, R+2 < |x-c|) → Clear (d+1) (dense (d+1) a) x R) := by
  induction d generalizing a with
  | zero =>
    have hz : dense 0 (diff a) = 0 := by simp [dense]
    refine ⟨fun _ hp he => (nonconstant hp he hz).elim,?_⟩
    intro x R _
    rw [Clear,← diff_dense,hz,Clear]
    exact ⟨or_iff_not_imp_left.mpr (fun hp _ _ he => nonconstant hp he hz),rfl⟩
  | succ d ih =>
    have hdc := (ih (diff a)).2
    have hits (x : ℝ) (hp : dense (d+1+1) a ≠ 0) (he : (dense (d+1+1) a).eval x = 0) :
        ∃ z ∈ centers (d+1) a, |(z:ℝ)-x| ≤ 2 := by
      let cs := (centers d (diff a)).toFinset
      have hz : (0:ℤ) ∈ cs := List.mem_toFinset.mpr (centers_zero d _)
      obtain ⟨c,hc,hm⟩ := cs.exists_min_image (fun c => |x-c|) ⟨0,hz⟩
      have hin : ∃ z ∈ expand (d+1) a c, |(z:ℝ)-x| ≤ 2 := by
        rcases le_or_gt |x-c| 4 with h|h
        · exact close_center _ _ _ _ h
        have hb : |x-c| ≤ box (d+1+1) a := by
          exact (hm 0 hz).trans (by simpa using root_box _ _ hp _ he)
        apply far_center _ _ _ _ _ hp he (nonconstant hp he) h rfl hb
        apply hdc
        intro u hu
        have hl := hm u (List.mem_toFinset.mpr hu)
        rw [← max_add_add_right]
        exact max_lt (by linarith) (by linarith)
      obtain ⟨z,hz',he'⟩ := hin
      exact ⟨z,List.mem_flatMap.mpr ⟨c,List.mem_toFinset.mp hc,hz'⟩,he'⟩
    refine ⟨hits,?_⟩
    intro x R hf
    rw [Clear,← diff_dense]
    refine ⟨or_iff_not_imp_left.mpr ?_,hdc x R (fun c hc => hf c (centers_keep _ _ _ hc))⟩
    intro hp y hy he
    obtain ⟨z,hz,he'⟩ := hits y hp he
    exact (hf z hz).not_ge ((abs_sub_le x y z).trans
      (add_le_add (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])))

def height : ℕ → Coeff → ℤ
  | 0, _ => 0
  | n+1, a => max |a n| (height n a)

theorem height_spec (n : ℕ) (a : Coeff) :
    0 ≤ height n a ∧ (∀ i < n, |a i| ≤ height n a) ∧
      ∀ B : ℤ, 0 ≤ B → (∀ i < n, |a i| ≤ B) → height n a ≤ B := by
  induction n with
  | zero => simp [height]
  | succ n ih =>
    rw [height]
    refine ⟨le_max_of_le_right ih.1,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact le_max_of_le_right (ih.2.1 i h)
      · exact le_max_left _ _
    intro B hb h
    exact max_le (h n (by omega)) (ih.2.2 B hb fun i hi => h i (by omega))

def cells (z : ℤ) : List ℤ := [z-2,z-1,z,z+1]

theorem cells_hit (z : ℤ) (x : ℝ) (hz : |(z:ℝ)-x| ≤ 2) :
    ∃ j ∈ cells z, (j:ℝ) ≤ x ∧ x ≤ j+1 := by
  rw [abs_le] at hz
  rcases le_total x ((z:ℝ)-1) with h|h
  · exact ⟨z-2,by simp [cells],by push_cast; constructor <;> linarith⟩
  rcases le_total x (z:ℝ) with h₁|h₁
  · exact ⟨z-1,by simp [cells],by push_cast; constructor <;> linarith⟩
  rcases le_total x ((z:ℝ)+1) with h₂|h₂
  · exact ⟨z,by simp [cells],h₁,h₂⟩
  · exact ⟨z+1,by simp [cells],by push_cast; constructor <;> linarith⟩

def output (d : ℕ) (a : Coeff) : List ℤ :=
  ((centers d a).flatMap cells).map (clip (height (d+1) a + 2))

theorem output_length (d : ℕ) (a : Coeff) : (output d a).length = 7^d * 4 := by
  rw [output,List.length_map,List.length_flatMap]
  change ((centers d a).map (fun _ => 4)).sum = _
  rw [List.map_const',List.sum_replicate,centers_length,smul_eq_mul]

theorem output_hits (d : ℕ) (a : Coeff) (hp : dense (d+1) a ≠ 0)
    (x : ℝ) (he : (dense (d+1) a).eval x = 0) :
    ∃ j ∈ output d a, (j:ℝ) ≤ x ∧ x ≤ j+1 := by
  obtain ⟨z,hz,hh⟩ := (centers_spec d a).1 x hp he
  obtain ⟨j,hj,hj'⟩ := cells_hit z x hh
  obtain ⟨h₀,h₁,_⟩ := height_spec (d+1) a
  have h₂ : |x| ≤ ((height (d+1) a + 1:ℤ):ℝ) := by
    apply root_bound _ _ hp _ (by omega) _ _ he
    intro i
    rw [dense_coeff]
    split
    · next hi => exact_mod_cast add_le_add_left (h₁ i hi) 1
    · rw [abs_zero]; exact_mod_cast (by omega : (0:ℤ)+1 ≤ height (d+1) a+1)
  have h₃ : |j| ≤ height (d+1) a+2 := by
    rw [abs_le,Int.cast_add,Int.cast_one] at h₂
    exact_mod_cast (show |(j:ℝ)| ≤ (height (d+1) a:ℝ)+2 by
      rw [abs_le]; constructor <;> linarith [h₂.1,h₂.2,hj'.1,hj'.2])
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₃
  refine ⟨j,List.mem_map.mpr ⟨j,List.mem_flatMap.mpr ⟨z,hz,hj⟩,?_⟩,hj'⟩
  rw [clip,min_eq_right h₅,max_eq_right h₄]

def coeffs (p : List ℤ) : Coeff := fun i => p[i]?.getD 0

theorem dense_real (d : ℕ) (p : List ℤ) (hd : (realPoly p).natDegree ≤ d) :
    dense (d+1) (coeffs p) = realPoly p := by
  ext i
  rw [dense_coeff]
  split
  · exact (real_coeff p i).symm
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def indices (d : ℕ) (p : List ℤ) := output d (coeffs p)

theorem bits (d : ℕ) (p : List ℤ) (z : ℤ) (hz : z ∈ indices d p) :
    (intBits z).length ≤ tau p + 3 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨h₁,_,h₂⟩ := height_spec (d+1) (coeffs p)
  have hh : height (d+1) (coeffs p) ≤ (2:ℤ)^tau p := by
    refine h₂ _ (by positivity) fun i _ => ?_
    rw [Int.abs_eq_natAbs]
    exact_mod_cast tau_fits p i
  have hl := clip_bound (height (d+1) (coeffs p)+2) j (by omega)
  have hu : |clip (height (d+1) (coeffs p)+2) j| < (2:ℤ)^(tau p+2) := by
    rw [pow_add]
    have := one_le_pow₀ (show 1 ≤ (2:ℤ) by decide) (n := tau p)
    omega
  rw [Int.abs_eq_natAbs] at hu
  have hm : (clip (height (d+1) (coeffs p)+2) j).natAbs.size ≤ tau p+2 :=
    Nat.size_le.mpr (by exact_mod_cast hu)
  rw [length_intBits]
  omega

theorem spec (d : ℕ) (p : List ℤ) (hp : realPoly p ≠ 0)
    (hd : (realPoly p).natDegree ≤ d) :
    (indices d p).length = 7^d * 4 ∧
    ((Code.list signedCode).enc (indices d p)).length ≤ 7^d * 4 * (2*tau p+8) + 1 ∧
    (∀ I ∈ (indices d p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ I ∈ (indices d p).map cell, I.Contains x := by
  have hl : (indices d p).length = 7^d * 4 := output_length _ _
  refine ⟨hl,?_,?_,?_⟩
  · simpa only [hl] using signed_list_size _ _ (bits d p)
  · intro I hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp [cell]
  intro x he
  rw [← dense_real d p hd] at hp he
  obtain ⟨j,hj,hc⟩ := output_hits _ _ hp _ he
  exact ⟨cell j,List.mem_map.mpr ⟨j,hj,rfl⟩,by simpa [cell,Interval.Contains] using hc⟩

end Fast

/-! ## Compilation of the fast cover to binary stacks

An expression can read a bounded prefix of the store. It writes one
canonical signed integer to the first free slot k and restores all other
registers. Its value has linear width and the whole call costs soft(L).
The frame condition allows nesting under an iteration counter. -/
namespace Fast.Machine
open Cmd Function

structure Context (α : Type) where
  product : Division.FastMultiply
  divide : FloorImpl
  L : α → ℕ
  positive : ∀ x, 1 ≤ L x
  base : ℕ
  valid : α → Store → Prop
  frame : ∀ {x σ τ}, valid x σ → (∀ i < base, τ i = σ i) → valid x τ

variable {α β : Type} {G : Context α}

def Linear (G : Context α) (w : α → ℕ) : Prop :=
  ∃ C : ℕ, ∀ x, w x ≤ C * G.L x

namespace Linear
variable {w v : α → ℕ}

theorem const (G : Context α) (k : ℕ) : Linear G (fun _ => k) :=
  ⟨k, fun x => Nat.le_mul_of_pos_right _ (G.positive x)⟩

theorem mono (h : Linear G w) (hv : ∀ x, v x ≤ w x) : Linear G v := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x => (hv x).trans (hC x)⟩

theorem add (h : Linear G w) (h' : Linear G v) : Linear G (fun x => w x + v x) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  exact ⟨C+D,fun x => by rw [Nat.add_mul]; exact Nat.add_le_add (hC x) (hD x)⟩

theorem scale (h : Linear G w) (k : ℕ) : Linear G (fun x => k*w x) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨k*C,fun x => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hC x)⟩

theorem soft (h : Linear G w) (D : Budget) :
    ∃ B : Budget, ∀ x, D.soft (w x) ≤ B.soft (G.L x) := by
  obtain ⟨C,hC⟩ := h
  have hm : PolySoft G.L (fun _ => 1) (fun x => (w x : ℝ)) := by
    refine ⟨0,Budget.unit.scale (C+1) (by positivity),fun x => ?_⟩
    rw [Budget.soft_scale,Budget.soft_unit,pow_zero,one_mul]
    have hx : (w x:ℝ) ≤ (C:ℝ)*G.L x := by exact_mod_cast hC x
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) C,Nat.cast_nonneg (α := ℝ) (G.L x)]
  exact (PolySoft.soft_comp (fun _ => le_rfl) hm D).to_soft G.positive

theorem time (h : Linear G w) :
    ∃ B : Budget, ∀ x, (w x : ℝ) ≤ B.soft (G.L x) := by
  simpa only [Budget.soft_unit] using h.soft Budget.unit

end Linear

def Free (k : ℕ) (σ : Store) : Prop := ∀ i, k ≤ i → σ i = []

theorem Free.mono {k l : ℕ} {σ : Store} (h : Free k σ) (hk : k ≤ l) : Free l σ :=
  fun i hi => h i (hk.trans hi)

theorem Free.put {k l : ℕ} {σ : Store} (h : Free k σ) (hk : k ≤ l) (w : List Bool) :
    Free (l+1) (update σ l w) := by
  intro i hi
  rw [update_of_ne (by omega : i ≠ l),h i (by omega)]

theorem Context.put {k : ℕ} {σ : Store} {x : α}
    (hv : G.valid x σ) (hk : G.base ≤ k) (w : List Bool) :
    G.valid x (update σ k w) :=
  G.frame hv (fun _ hi => update_of_ne (by omega) _ _)

def width (z : ℤ) := (intBits z).length

structure Expr (G : Context α) (f : α → ℤ) where
  code : ℕ → Cmd
  size : Linear G (fun x => width (f x))
  runs : ∀ k, G.base ≤ k → ∃ B : Budget, ∀ x σ, G.valid x σ → Free k σ →
    ∃ t : ℕ, (t:ℝ) ≤ B.soft (G.L x) ∧
      Cmd.Runs (code k) σ t (update σ k (intBits (f x)))

def pushWord (k : ℕ) : List Bool → Cmd
  | [] => .skip
  | b::bs => .seq (pushWord k bs) (.push k b)

theorem pushWord_runs (k : ℕ) (w : List Bool) (σ : Store) :
    Runs (pushWord k w) σ w.length (update σ k (w ++ σ k)) := by
  induction w with
  | nil => simpa [pushWord] using (Runs.skip (σ := σ))
  | cons b bs ih =>
    have h := ih.seq (Runs.push (r := k) (a := b))
    simpa only [pushWord,update_self,update_idem,List.cons_append,List.length_cons] using h

namespace Expr

def const (G : Context α) (z : ℤ) : Expr G (fun _ => z) where
  code k := pushWord k (intBits z)
  size := Linear.const _ _
  runs k _ := by
    obtain ⟨B,h⟩ := (Linear.const G (intBits z).length).time
    refine ⟨B,fun x σ _ hf => ⟨_,h x,?_⟩⟩
    simpa only [hf k le_rfl,List.append_nil] using pushWord_runs k (intBits z) σ

def read (G : Context α) (f : α → ℤ) (j : ℕ) (hj : j < G.base)
    (h : ∀ x σ, G.valid x σ → σ j = intBits (f x))
    (hw : Linear G (fun x => width (f x))) : Expr G f where
  code k := Cmd.copy j k (k+1)
  size := hw
  runs k hk := by
    obtain ⟨B,ht⟩ := ((hw.scale 9).add (Linear.const G 2)).time
    refine ⟨B,fun x σ hv hf => ⟨_,ht x,?_⟩⟩
    have hc := Cmd.copy_runs (show j ≠ k by omega) (show j ≠ k+1 by omega)
      (show k ≠ k+1 by omega) σ (hf _ (by omega))
    rw [h x σ hv,hf k le_rfl,List.append_nil] at hc
    exact hc

variable {f g z : α → ℤ}

/-- Layout with two successive occupied input slots, allowing either 0,1
(division) or 1,2 (signed add, subtract, multiply). -/
def args (o : ℕ) (a b : ℤ) : Store := fun i =>
  if i = o then intBits a else if i = o+1 then intBits b else []

theorem shift_run (op : Cmd) (a b z : ℤ) (o k t : ℕ) (σ : Store)
    (hf : Free k σ) (h : Runs op (args o a b) t (Division.wordResult (intBits z))) :
    Runs (op.rename (fun i => k+i))
      (update (update σ (k+o) (intBits a)) (k+o+1) (intBits b)) t
      (update σ k (intBits z)) := by
  have hin : Injective (fun i => k+i) := fun _ _ => Nat.add_left_cancel
  have hh := h.rename hin σ
  have he : graft (fun i => k+i) (args o a b) σ =
      update (update σ (k+o) (intBits a)) (k+o+1) (intBits b) := by
    funext r
    rw [Division.graft_block]
    by_cases h₁ : r = k+o
    · subst r; simp [args]
    by_cases h₂ : r = k+o+1
    · subst r
      rw [update_self,show k+o+1-k = o+1 by omega]
      simp [args,show ¬ k+o+1 < k by omega]
    rw [update_of_ne h₂,update_of_ne h₁]
    split
    · rfl
    · simp [args,show r-k ≠ o by omega,show r-k ≠ o+1 by omega,hf r (by omega)]
  rw [he] at hh
  apply hh.congr
  funext r
  rw [Division.graft_block]
  by_cases h₁ : r = k
  · subst r; simp [Division.wordResult]
  rw [update_of_ne h₁]
  split
  · rfl
  · simp [Division.wordResult,show r-k ≠ 0 by omega,hf r (by omega)]

def binary (p : Expr G f) (q : Expr G g) (z : α → ℤ) (o : ℕ) (op : Cmd)
    (hs : ∀ x, width (z x) ≤ width (f x) + width (g x))
    (hop : ∃ D : Budget, ∀ x, ∃ t : ℕ,
      (t:ℝ) ≤ D.soft (width (f x) + width (g x)) ∧
      Runs op (args o (f x) (g x)) t (Division.wordResult (intBits (z x)))) :
    Expr G z where
  code k := p.code (k+o) ;; q.code (k+o+1) ;; op.rename (fun i => k+i)
  size := (p.size.add q.size).mono hs
  runs k hk := by
    obtain ⟨B,hp⟩ := p.runs (k+o) (by omega)
    obtain ⟨C,hq⟩ := q.runs (k+o+1) (by omega)
    obtain ⟨D,hd⟩ := hop
    obtain ⟨E,he⟩ := (p.size.add q.size).soft D
    refine ⟨B.join (C.join E),fun x σ hv hf => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hp x σ hv (hf.mono (by omega))
    obtain ⟨u,hu,hu'⟩ := hq x _ (Context.put hv (by omega : G.base ≤ k+o) (intBits (f x)))
      (hf.put (by omega) _)
    obtain ⟨v,hv₁,hv₂⟩ := hd x
    refine ⟨_,?_,ht'.seq (hu'.seq (shift_run _ _ _ _ _ _ _ _ hf hv₂))⟩
    push_cast
    exact (add_le_add ht ((add_le_add hu (hv₁.trans (he x))).trans
      (C.soft_add_le E _))).trans (B.soft_add_le _ _)

def arith (p : Expr G f) (q : Expr G g) (sub : Bool) :
    Expr G (fun x => if sub then f x - g x else f x + g x) :=
  binary p q _ 1 (Multiply.Stack.arithCmd sub) (fun x => Multiply.Stack.result_width sub _ _) (by
    obtain ⟨T,ht,hr⟩ := Cmd.affordable_iff.mp (Multiply.Stack.arithCmd_affordable sub)
    obtain ⟨B,h⟩ := ht.to_soft (by intro i; simp only [Multiply.Stack.width,length_intBits]; omega)
    refine ⟨B,fun x => ⟨_,h (f x,g x),?_⟩⟩
    apply (hr (f x,g x)).congr
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl)

def add (p : Expr G f) (q : Expr G g) : Expr G (fun x => f x + g x) := p.arith q false
def sub (p : Expr G f) (q : Expr G g) : Expr G (fun x => f x - g x) := p.arith q true

def mul (p : Expr G f) (q : Expr G g) : Expr G (fun x => f x * g x) :=
  binary p q _ 1 G.product.cleanProgram (fun x => by
    have h := Division.product_size (f x).natAbs (g x).natAbs
    simp only [width,length_intBits,Int.natAbs_mul]
    omega) (by
    obtain ⟨T,ht,hr⟩ := Cmd.affordable_iff.mp G.product.clean_affordable
    obtain ⟨B,h⟩ := ht.to_soft (by intro i; simp only [Division.argLength,length_intBits]; omega)
    exact ⟨B,fun x => ⟨_,h (f x,g x),hr (f x,g x)⟩⟩)

theorem quotient_eq (F : FloorImpl) (u : Fraction) : F.q u = u.a / u.b := by
  obtain ⟨hl,hu⟩ := F.correct u
  exact le_antisymm ((Int.le_ediv_iff_mul_le u.pos).mpr (by rwa [mul_comm]))
    ((Int.ediv_le_iff_le_mul u.pos).mpr (by linarith))

def divPos (p : Expr G f) (q : Expr G g) (hg : ∀ x, 0 < g x) :
    Expr G (fun x => f x / g x) :=
  binary p q _ 0 G.divide.cmd (fun x => by
    have ha : 0 < (g x).toNat := by have := hg x; omega
    have ht := (Division.signedNewton_size (f x) _ ha).1
    rw [Division.signedNewton_correct _ _ ha,Division.divRem,
      Int.toNat_of_nonneg (hg x).le] at ht
    dsimp only at ht
    simp only [width,length_intBits]
    omega) (by
    obtain ⟨T,ht,hr⟩ := Cmd.affordable_iff.mp G.divide.cost
    obtain ⟨B,h⟩ := ht.to_soft (by intro i; simp only [Fraction.bits,length_intBits]; omega)
    refine ⟨B,fun x => ?_⟩
    let v : Fraction := ⟨f x,g x,hg x⟩
    have h₂ := hr v
    rw [quotient_eq] at h₂
    have he : v.store = args 0 (f x) (g x) := by
      funext i
      match i with
      | 0 | 1 | _+2 => rfl
    rw [he] at h₂
    exact ⟨_,h v,h₂⟩)

def negCase (p : Expr G f) (q : Expr G g) (r : Expr G z) :
    Expr G (fun x => if f x < 0 then g x else z x) where
  code k := p.code k ;; .branch k .skip (.seq (.clear k) (r.code k)) (.seq (.clear k) (q.code k))
  size := (q.size.add r.size).mono (by intro x; split <;> omega)
  runs k hk := by
    obtain ⟨B,hp⟩ := p.runs k hk
    obtain ⟨C,hq⟩ := q.runs k hk
    obtain ⟨D,hr⟩ := r.runs k hk
    obtain ⟨E,he⟩ := ((p.size.scale 2).add (Linear.const G 2)).time
    refine ⟨(B.join E).join (C.join D),fun x σ hv hf => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hp x σ hv hf
    have hc := clear_runs k (update σ k (intBits (f x)))
    rw [update_self,update_idem,← hf k le_rfl,update_eq_self] at hc
    have bound (u : ℕ) (hu : (u:ℝ) ≤ (C.join D).soft (G.L x)) :
        ((t+(2*(intBits (f x)).length + 1 + u + 1):ℕ):ℝ) ≤
          ((B.join E).join (C.join D)).soft (G.L x) := by
      have hsum := (add_le_add ((add_le_add ht (he x)).trans (B.soft_add_le E _)) hu).trans
        ((B.join E).soft_add_le (C.join D) _)
      unfold width at hsum
      push_cast at hsum ⊢
      linarith
    by_cases hx : f x < 0
    · obtain ⟨u,hu,hu'⟩ := hq x σ hv hf
      refine ⟨_,bound u (hu.trans (C.soft_le_join_left D _)),ht'.seq
        (Cmd.Runs.branch (T := 2*(intBits (f x)).length + 1 + u) ?_)⟩
      rw [update_self,ite_eq_left hx]
      simpa only [intBits,decide_eq_true hx,Cmd.select] using hc.seq hu'
    · obtain ⟨u,hu,hu'⟩ := hr x σ hv hf
      refine ⟨_,bound u (hu.trans (C.soft_le_join_right D _)),ht'.seq
        (Cmd.Runs.branch (T := 2*(intBits (f x)).length + 1 + u) ?_)⟩
      rw [update_self,ite_eq_right hx]
      simpa only [intBits,decide_eq_false hx,Cmd.select] using hc.seq hu'

def congr (p : Expr G f) (h : ∀ x, f x = g x) : Expr G g :=
  funext h ▸ p

def ifNonpos (p : Expr G f) (q : Expr G g) (r : Expr G z) :
    Expr G (fun x => if f x ≤ 0 then g x else z x) :=
  ((p.sub (const G 1)).negCase q r).congr (by intro x; split_ifs <;> omega)

def neg (p : Expr G f) : Expr G (fun x => - f x) :=
  ((const G 0).sub p).congr (by simp)

def abs (p : Expr G f) : Expr G (fun x => |f x|) :=
  (p.negCase p.neg p).congr (by
    intro x
    split
    · next h => exact (abs_of_neg h).symm
    · next h => exact (abs_of_nonneg (not_lt.mp h)).symm)

def min (p : Expr G f) (q : Expr G g) : Expr G (fun x => Min.min (f x) (g x)) :=
  ((p.sub q).negCase p q).congr (by intro x; split <;> omega)

def max (p : Expr G f) (q : Expr G g) : Expr G (fun x => Max.max (f x) (g x)) :=
  ((p.sub q).negCase q p).congr (by intro x; split <;> omega)

def div (p : Expr G f) (q : Expr G g) : Expr G (fun x => safeDiv (f x) (g x)) :=
  p.divPos ((const G 1).max q) (fun _ => lt_of_lt_of_le (by decide : (0:ℤ)<1) (le_max_left _ _))

def clamp (p : Expr G f) (q : Expr G g) : Expr G (fun x => clip (f x) (g x)) :=
  p.neg.max (p.min q)

def pow (p : Expr G f) : (k : ℕ) → Expr G (fun x => (f x)^k)
  | 0 => (const _ 1).congr (by simp)
  | k+1 => ((p.pow k).mul p).congr (by simp [pow_succ])

def sum (n : ℕ) (a : α → ℕ → ℤ) (e : ∀ i < n, Expr G (fun x => a x i)) :
    Expr G (fun x => ∑ i ∈ Finset.range n, a x i) :=
  match n with
  | 0 => (const _ 0).congr (by simp)
  | n+1 => ((sum n a fun i hi => e i (by omega)).add (e n (by omega))).congr
      (by simp [Finset.sum_range_succ])

end Expr

/-- Consume a fixed block. Add a zero digit to the second stack only
when the block is complete. -/
def block (i j : ℕ) : ℕ → Cmd
  | 0 => .push j false
  | k+1 =>
    let c := Cmd.pop i ;; block i j k
    .branch i .skip c c

def two (σ : Store) (i j : ℕ) (u v : List Bool) : Store :=
  update (update σ i u) j v

theorem block_runs {i j : ℕ} (hij : i ≠ j) (σ : Store) (xs ys : List Bool) (k : ℕ) :
    Runs (block i j k) (two σ i j xs ys) (2*k+1)
      (two σ i j (xs.drop k) (if k ≤ xs.length then false::ys else ys)) := by
  induction k generalizing xs with
  | zero => simpa [two,block] using (Runs.push (σ := two σ i j xs ys) (r := j) (a := false))
  | succ k ih =>
    rw [block]
    refine Runs.branch ?_
    have he : two σ i j xs ys i = xs := by simp [two,hij]
    rw [he]
    cases xs with
    | nil =>
      simp only [select,List.drop_nil,List.length_nil]
      exact Runs.skip.mono (by omega)
    | cons b xs =>
      have hp : Runs (.pop i) (two σ i j (b::xs) ys) 1 (two σ i j xs ys) := by
        apply Runs.pop.congr
        rw [he,List.tail_cons,two,update_comm hij.symm,update_idem]
        rfl
      simp only [List.drop_succ_cons,List.length_cons,Nat.succ_le_succ_iff]
      cases b <;> exact (hp.seq (ih xs)).mono (by omega)

theorem blocks_runs {i j : ℕ} (hij : i ≠ j) (σ : Store) (xs ys : List Bool)
    (k : ℕ) (hk : 0 < k) :
    Runs (.loop i (block i j k)) (two σ i j xs ys) ((2*k+2)*xs.length+1)
      (two σ i j [] (List.replicate (xs.length/k) false ++ ys)) := by
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs ys with
  | ind n ih =>
    have he : two σ i j xs ys i = xs := by simp [two,hij]
    by_cases hz : n = 0
    · subst n
      rw [List.length_eq_zero_iff.mp hz] at he ⊢
      simpa using (Runs.done (c := block i j k) he)
    have hne : two σ i j xs ys i ≠ [] := by rw [he]; exact List.ne_nil_of_length_pos (by omega)
    have hh := block_runs hij σ xs ys k
    rw [hn] at hh
    have ht : (2*k+1)+((2*k+2)*(n-k)+1)+1 ≤ (2*k+2)*n+1 := by
      have hl := Nat.mul_le_mul_left (2*k+2) (show n-k+1 ≤ n by omega)
      rw [Nat.mul_add,Nat.mul_one] at hl
      omega
    by_cases h : k ≤ n
    · rw [ite_eq_left h] at hh
      have hu := ih (n-k) (by omega) (xs.drop k) (false::ys) (by simp [hn])
      rw [Nat.div_eq_sub_div hk h,List.replicate_succ',List.append_assoc,List.singleton_append]
      exact (Runs.again hne hh hu).mono ht
    · rw [ite_eq_right h] at hh
      have hu := ih (n-k) (by omega) (xs.drop k) ys (by simp [hn])
      rw [Nat.div_eq_of_lt (by omega : n < k)]
      simp only [show n-k = 0 by omega,Nat.zero_div] at hu ht
      exact (Runs.again hne hh hu).mono ht

def scaleCmd (i k : ℕ) := (push (i+1) true ;; loop i (block i (i+1) k) ;;
  push (i+1) false) ;; Multiply.Stack.move (i+1) i (i+2)

theorem scale_width (k : ℕ) (z : ℤ) : width (scale k z) ≤ width z+2 := by
  rw [width,scale,Division.pow_word]
  simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil,width]
  have := Nat.div_le_self (intBits z).length k
  omega

theorem scale_runs (σ : Store) (i k : ℕ) (z : ℤ) (hf : Free i σ) (hk : 0 < k) :
    Runs (scaleCmd i k) (update σ i (intBits z)) ((2*k+10)*width z+21)
      (update σ i (intBits (scale k z))) := by
  have h₁ : Runs (push (i+1) true) (update σ i (intBits z)) 1
      (two σ i (i+1) (intBits z) [true]) := by
    apply Runs.push.congr
    rw [update_of_ne (by omega : i+1 ≠ i),hf _ (by omega)]
    rfl
  have h₂ := blocks_runs (show i ≠ i+1 by omega) σ (intBits z) [true] k hk
  have h₃ := h₂.seq (Runs.push (r := i+1) (a := false))
  have hh : update σ i [] = σ := by rw [← hf i le_rfl,update_eq_self]
  simp only [two,hh,update_self,update_idem,← Division.pow_word] at h₃
  have hm := Multiply.Stack.move_runs (a := i+1) (b := i) (t := i+2)
    (by omega) (by omega) (by omega) (update σ (i+1) (intBits (scale k z)))
    (by rw [update_of_ne (by omega : i+2 ≠ i+1),hf _ (by omega)])
  have hh' : update σ (i+1) [] = σ := by rw [← hf _ (by omega : i ≤ i+1),update_eq_self]
  rw [update_self,update_idem,hh',update_of_ne (by omega : i ≠ i+1),hf i le_rfl,
    List.append_nil] at hm
  apply ((h₁.seq h₃).seq hm).mono
  have h₄ := scale_width k z
  unfold width at *
  nlinarith

def Expr.scaleBy {f : α → ℤ} (p : Expr G f) (k : ℕ) : Expr G (fun x => scale k (f x)) :=
  match k with
  | 0 => (Expr.const _ 1).congr (by simp [scale])
  | k+1 => {
    code := fun i => p.code i ;; scaleCmd i (k+1)
    size := (p.size.add (Linear.const _ 2)).mono (fun _ => scale_width _ _)
    runs := by
      intro i hi
      obtain ⟨B,hb⟩ := p.runs i hi
      obtain ⟨D,hd⟩ := ((p.size.scale (2*(k+1)+10)).add (Linear.const G 21)).time
      refine ⟨B.join D,fun x σ hv hf => ?_⟩
      obtain ⟨t,ht,ht'⟩ := hb x σ hv hf
      refine ⟨_,?_,ht'.seq (scale_runs _ _ _ _ hf (Nat.succ_pos _))⟩
      rw [Nat.cast_add]
      exact (add_le_add ht (hd x)).trans (B.soft_add_le D _)
  }

/-! ### A logarithmic counter and a clipped iteration -/

/-- The step may read the previous value at stack k but not the clock.
The index in the context is used only in the proof. -/
def Context.extend (G : Context α) (k : ℕ) (v : α → ℕ → ℤ) : Context (α × ℕ) where
  product := G.product
  divide := G.divide
  L y := G.L y.1
  positive y := G.positive y.1
  base := Max.max G.base (k+1)
  valid y σ := G.valid y.1 σ ∧ σ k = intBits (v y.1 y.2)
  frame := by
    intro y σ τ h hv
    exact ⟨G.frame h.1 (fun i hi => hv i (by omega)),(hv k (by omega)).trans h.2⟩

def Expr.lift {f : α → ℤ} (p : Expr G f) (k : ℕ) (v : α → ℕ → ℤ) :
    Expr (G.extend k v) (fun y => f y.1) where
  code := p.code
  size := by
    obtain ⟨C,h⟩ := p.size
    exact ⟨C,fun y => h y.1⟩
  runs i hi := by
    obtain ⟨B,hb⟩ := p.runs i (le_trans (le_max_left _ _) hi)
    exact ⟨B,fun y σ hv => hb y.1 σ hv.1⟩

def Expr.current {b : α → ℤ} (B : Expr G b) (k : ℕ) (v : α → ℕ → ℤ)
    (h : ∀ x i, width (v x i) ≤ width (b x)) :
    Expr (G.extend k v) (fun y => v y.1 y.2) :=
  Expr.read _ _ k (by simp [Context.extend]) (fun _ _ => And.right) (by
    obtain ⟨C,hc⟩ := B.size
    exact ⟨C,fun y => (h y.1 y.2).trans (hc y.1)⟩)

def countCmd (k : ℕ) := Division.roundLoop.rename (fun i => k+1+i)

theorem count_runs (k : ℕ) (σ : Store) (hf : Free (k+1) σ) (b : ℤ) :
    Runs (countCmd k) (update σ (k+6) (intBits b)) (22*width b+1)
      (update σ (k+8) (List.replicate (clock b) false)) := by
  let u : Store := fun r => if r = 5 then intBits b else []
  have h := Division.rounds_runs (width b) u rfl rfl
  have hin : Injective (fun i => k+1+i) := fun _ _ => Nat.add_left_cancel
  have ht := h.rename hin σ
  have he : graft (fun i => k+1+i) u σ = update σ (k+6) (intBits b) := by
    funext r
    rw [Division.graft_block]
    by_cases hr : r = k+6
    · subst r
      simp [u,show k+6-(k+1) = 5 by omega]
    rw [update_of_ne hr]
    split
    · rfl
    · simp [u,show r-(k+1) ≠ 5 by omega,hf r (by omega)]
  rw [graft_update hin,graft_update hin,he,update_idem,show u 7 = [] by rfl,
    List.append_nil] at ht
  have h₀ : update σ (k+6) [] = σ := by
    rw [← hf _ (by omega : k+1 ≤ k+6),update_eq_self]
  rw [show k+1+5 = k+6 by omega,h₀] at ht
  exact ht

def tick (k : ℕ) (c : Cmd) : Cmd :=
  c ;; clear k ;; Multiply.Stack.move (k+9) k (k+10) ;; pop (k+8)

def state (σ : Store) (k : ℕ) (z : ℤ) (m : ℕ) :=
  two σ k (k+8) (intBits z) (List.replicate m false)

theorem tick_runs (σ : Store) (k : ℕ) (hf : Free k σ) (z w : ℤ) (m t : ℕ) (c : Cmd)
    (h : Runs c (state σ k z (m+1)) t (update (state σ k z (m+1)) (k+9) (intBits w))) :
    Runs (tick k c) (state σ k z (m+1)) (t+(2*width z+1)+(8*width w+2)+1)
      (state σ k w m) := by
  let u := update (state σ k z (m+1)) (k+9) (intBits w)
  have hc := clear_runs k u
  have hm := Multiply.Stack.move_runs (a := k+9) (b := k) (t := k+10)
    (by omega) (by omega) (by omega) (update u k [])
    (by simp [u,state,two,hf (k+10) (by omega)])
  have h₁ : u k = intBits z := by simp [u,state,two]
  have h₂ : u (k+9) = intBits w := by simp [u]
  rw [h₁] at hc
  rw [update_of_ne (by omega : k+9 ≠ k),h₂,update_self,List.append_nil] at hm
  have hp := (hc.seq (hm.seq (Runs.pop (r := k+8))))
  rw [show t+(2*width z+1)+(8*width w+2)+1 = t+((2*width z+1)+(8*width w+2+1)) by omega]
  apply (h.seq hp).congr
  funext i
  by_cases h₃ : i = k
  · subst i; simp [state,two]
  by_cases h₄ : i = k+8
  · subst i; simp [u,state,two,List.replicate_succ]
  by_cases h₅ : i = k+9
  · subst i; simp [u,state,two,hf (k+9) (by omega)]
  simp [u,state,two,h₃,h₄,h₅]

/-- Each execution of the body has the same time allowance T, independent
of the index and the previous clipped value. -/
theorem loop_runs (k : ℕ) (σ : Store) (hf : Free k σ) (v : ℕ → ℤ) (K W T : ℕ)
    (c : Cmd) (hw : ∀ i, width (v i) ≤ W)
    (h : ∀ i < K, let u := state σ k (v i) (K-i)
       Runs c u T (update u (k+9) (intBits (v (i+1))))) :
    Runs (loop (k+8) (tick k c)) (state σ k (v 0) K)
      (K*(T+10*W+5)+1) (update σ k (intBits (v K))) := by
  let s (i : ℕ) := state σ k (v i) (K-i)
  have h₀ (i : ℕ) (hi : i < K) : s i (k+8) ≠ [] := by
    simp [s,state,two,show K-i = K-(i+1)+1 by omega,List.replicate_succ]
  have h₁ : s K (k+8) = [] := by simp [s,state,two]
  have h₂ (i : ℕ) (hi : i < K) : Runs (tick k c) (s i) (T+10*W+4) (s (i+1)) := by
    have hi' : K-i = K-(i+1)+1 := by omega
    have hr := h i hi
    dsimp only at hr
    rw [hi'] at hr
    unfold s
    rw [hi']
    apply (tick_runs _ _ hf _ _ _ _ c hr).mono
    have := hw i
    have := hw (i+1)
    omega
  have hr := Runs.loop_uniform h₀ h₁ h₂
  apply hr.congr
  unfold s state two
  rw [Nat.sub_self,List.replicate_zero,update_comm (by omega : k ≠ k+8),
    ← hf (k+8) (by omega),update_eq_self]

theorem loop_time (D : Budget) {b : α → ℤ} (hb : Linear G (fun x => width (b x))) :
    ∃ E : Budget, ∀ x (t : ℕ), (t:ℝ) ≤ D.soft (G.L x) →
      ((22*width (b x)+1+(clock (b x)*(t+10*width (b x)+5)+1):ℕ):ℝ) ≤ E.soft (G.L x) := by
  obtain ⟨B,hB⟩ := Division.reciprocal_budget D
  have hL : Linear G G.L := ⟨1,by simp⟩
  obtain ⟨E,hE⟩ := (hL.add hb).soft B
  refine ⟨E,fun x t ht => ?_⟩
  let n := G.L x + width (b x)
  have hn := G.positive x
  have hw : width (b x) ≤ n := Nat.le_add_left _ _
  have hK : clock (b x) ≤ n.size := Nat.size_le_size hw
  have ht' := hB n t (by unfold n; omega) (ht.trans (D.soft_mono (by unfold n; omega)))
  apply le_trans _ (ht'.trans (hE x))
  apply Nat.cast_le.mpr
  unfold Division.reciprocalTime
  apply Nat.add_le_add (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul hK (by omega)) _

def Expr.repeat {v : α → ℕ → ℤ} {b : α → ℤ} (B : Expr G b)
    (init : Expr G (fun x => v x 0)) (h : ∀ x i, width (v x i) ≤ width (b x))
    (next : ∀ k, Expr (G.extend k v) (fun y => v y.1 (y.2+1))) :
    Expr G (fun x => v x (clock (b x))) where
  code k := init.code k ;; B.code (k+6) ;; countCmd k ;;
    loop (k+8) (tick k ((next k).code (k+9)))
  size := B.size.mono (fun x => h x _)
  runs k hk := by
    obtain ⟨P,hP⟩ := init.runs k hk
    obtain ⟨Q,hQ⟩ := B.runs (k+6) (by omega)
    obtain ⟨D,hD⟩ := (next k).runs (k+9) (by simp [Context.extend]; omega)
    obtain ⟨E,hE⟩ := loop_time D B.size
    refine ⟨P.join (Q.join E),fun x σ hv hf => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hP x σ hv hf
    have hv' := Context.put hv hk (intBits (v x 0))
    have hf' := hf.put le_rfl (intBits (v x 0))
    obtain ⟨u,hu,hu'⟩ := hQ x _ hv' (hf'.mono (by omega))
    have hc := count_runs k _ hf' (b x)
    let T := ⌊D.soft (G.L x)⌋₊
    have hT : (T:ℝ) ≤ D.soft (G.L x) := Nat.floor_le (D.soft_nonneg _)
    have hr := loop_runs k σ hf (v x) (clock (b x)) (width (b x)) T
      ((next k).code (k+9)) (h x) (by
        intro i _
        let s := state σ k (v x i) (clock (b x)-i)
        have h₁ : (G.extend k v).valid (x,i) s := by
          refine ⟨Context.put (Context.put hv hk _) (by omega : G.base ≤ k+8) _,?_⟩
          simp [s,state,two]
        have h₂ : Free (k+9) s := (hf.put le_rfl _).put (by omega) _
        obtain ⟨w,hw,hw'⟩ := hD (x,i) s h₁ h₂
        exact hw'.mono (Nat.le_floor hw))
    refine ⟨_,?_,ht'.seq (hu'.seq (hc.seq hr))⟩
    rw [Nat.cast_add,Nat.cast_add]
    exact (add_le_add ht ((add_le_add hu (hE x T hT)).trans
      (Q.soft_add_le E _))).trans (P.soft_add_le _ _)

/-! ### Sharing of intermediate values in straight-line code -/

def Context.bind (G : Context α) (k : ℕ) (f : α → ℤ) : Context α where
  product := G.product
  divide := G.divide
  L := G.L
  positive := G.positive
  base := Max.max G.base (k+1)
  valid x σ := G.valid x σ ∧ σ k = intBits (f x)
  frame := by
    intro x σ τ h hv
    exact ⟨G.frame h.1 (fun i hi => hv i (by omega)),(hv k (by omega)).trans h.2⟩

variable {f g : α → ℤ}

def Expr.weaken (p : Expr G f) (k : ℕ) (g : α → ℤ) : Expr (G.bind k g) f where
  code := p.code
  size := p.size
  runs i hi := by
    obtain ⟨B,hb⟩ := p.runs i (le_trans (le_max_left _ _) hi)
    exact ⟨B,fun y σ hv => hb y σ hv.1⟩

def Expr.bound (p : Expr G f) (k : ℕ) : Expr (G.bind k f) f :=
  Expr.read _ _ k (by simp [Context.bind]) (fun _ _ => And.right) p.size

def restore (k : ℕ) := clear k ;; Multiply.Stack.move (k+1) k (k+2)

theorem restore_runs (k : ℕ) (σ : Store) (hf : Free k σ) (a b : ℤ) :
    Runs (restore k) (two σ k (k+1) (intBits a) (intBits b))
      (2*width a+1+(8*width b+2)) (update σ k (intBits b)) := by
  have hc := clear_runs k (two σ k (k+1) (intBits a) (intBits b))
  have he : two σ k (k+1) (intBits a) (intBits b) k = intBits a := by simp [two]
  rw [he,two,update_comm (by omega : k+1 ≠ k),update_idem] at hc
  have he' : update σ k [] = σ := by rw [← hf k le_rfl,update_eq_self]
  rw [he'] at hc
  have hm := Multiply.Stack.move_runs (a := k+1) (b := k) (t := k+2) (by omega)
    (by omega) (by omega) (update σ (k+1) (intBits b)) (by simp [hf _ (by omega : k ≤ k+2)])
  have he'' : update σ (k+1) [] = σ := by rw [← hf _ (by omega : k ≤ k+1),update_eq_self]
  rw [update_self,update_of_ne (by omega : k ≠ k+1),hf k le_rfl,List.append_nil,
    update_idem,he''] at hm
  exact hc.seq hm

/-- Evaluate p once, use its value in q through register k, then reclaim
the slot by transferring the result back. -/
def Expr.bind (p : Expr G f) (q : ∀ k, Expr (G.bind k f) g) : Expr G g where
  code k := p.code k ;; (q k).code (k+1) ;; restore k
  size := (q 0).size
  runs k hk := by
    obtain ⟨P,hp⟩ := p.runs k hk
    obtain ⟨Q,hq⟩ := (q k).runs (k+1) (by simp [Context.bind]; omega)
    have hw : Linear G (fun x => width (g x)) := (q k).size
    obtain ⟨B,hB⟩ := (((p.size.scale 2).add (Linear.const G 1)).add
      ((hw.scale 8).add (Linear.const G 2))).time
    refine ⟨P.join (Q.join B),fun x σ hv hf => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hp x σ hv hf
    obtain ⟨u,hu,hu'⟩ := hq x _ ⟨Context.put hv hk (intBits (f x)),update_self ..⟩
      (hf.put le_rfl _)
    refine ⟨_,?_,ht'.seq (hu'.seq (restore_runs _ _ hf (f x) (g x)))⟩
    rw [Nat.cast_add,Nat.cast_add]
    exact (add_le_add ht ((add_le_add hu (hB x)).trans
      (Q.soft_add_le B _))).trans (P.soft_add_le _ _)

/-- Sharing the accumulator avoids duplicating the code for the entire
remaining list at each minimum. -/
def Expr.least (p : Expr G f) (q : Expr G g) :
    Expr G (fun x => Min.min (f x) (g x)) :=
  q.bind fun k => (p.weaken k g).min (q.bound k)

/-- Programs for the finite family of coefficient projections. -/
structure Vector (G : Context α) (n : ℕ) (a : α → Coeff) where
  get : ∀ i < n, Expr G (fun x => a x i)

namespace Vector
variable {n : ℕ} {a : α → Coeff} {c s : α → ℤ}

def weaken (p : Vector G n a) (k : ℕ) (g : α → ℤ) : Vector (G.bind k g) n a :=
  ⟨fun i h => (p.get i h).weaken k g⟩

def lift (p : Vector G n a) (k : ℕ) (v : α → ℕ → ℤ) :
    Vector (G.extend k v) n (fun y => a y.1) :=
  ⟨fun i h => (p.get i h).lift k v⟩

def derivative (p : Vector G (n+1) a) : Vector G n (fun x => diff (a x)) :=
  ⟨fun i h => (p.get (i+1) (by omega)).mul (Expr.const _ (i+1 : ℤ))⟩

def evaluate (p : Vector G n a) (z : Expr G f) :
    Expr G (fun x => valueAt n (a x) (f x)) :=
  Expr.sum n (fun x i => a x i * (f x)^i) fun i hi => (p.get i hi).mul (z.pow i)

def limit (p : Vector G n a) : Expr G (fun x => box n (a x)) :=
  (Expr.const G 2).add (Expr.sum n (fun x i => (a x i)^2) fun i hi =>
    (p.get i hi).pow 2)

def heightExpr : (m : ℕ) → Vector G m a → Expr G (fun x => height m (a x))
  | 0, _ => Expr.const G 0
  | m+1, p =>
    let q := heightExpr m ⟨fun i hi => p.get i (by omega)⟩
    q.bind fun k => ((p.get m (by omega)).abs.weaken k _).max (q.bound k)

def shiftCoeff (p : Vector G n a) (z : Expr G c) (j : ℕ) :
    Expr G (fun x => translate n (a x) (c x) j) :=
  Expr.sum n (fun x i => a x i * (c x)^(i-j) * i.choose j) fun i hi =>
    ((p.get i hi).mul (z.pow (i-j))).mul (Expr.const G (i.choose j))

def weightExpr (p : Vector G n a) (z : Expr G c) (ij : ℕ × ℕ) :
    Expr G (fun x => weight (translate n (a x) (c x)) ij) :=
  ((p.shiftCoeff z ij.1).abs.div (p.shiftCoeff z ij.2).abs).scaleBy (ij.2-ij.1)

def probeExpr (p : Vector G n a) (z : Expr G c) (d : Expr G s) (u : Expr G f) :
    Expr G (fun x => probe n (a x) (c x) (s x) (f x)) :=
  p.evaluate (z.add (d.mul u))

def crossExpr (p : Vector G n a) (z : Expr G c) (d : Expr G s) (u : Expr G f) :
    Expr G (fun x => cross n (a x) (c x) (s x) (f x)) :=
  (p.probeExpr z d (Expr.const _ 3)).mul (p.probeExpr z d u)

def updateExpr (p : Vector G (n+1) a) (z : Expr G f) :
    Expr G (fun x => step n (a x) (f x)) :=
  let b := p.derivative.evaluate z
  p.limit.clamp (z.sub (((p.evaluate z).mul b).div (b.mul b)))

theorem iter_width (n : ℕ) (a : Coeff) (z : ℤ) (i : ℕ) :
    width (iterate n a z i) ≤ width (box (n+1) a) := by
  have hm := iterate_bound n a z i
  rw [Int.abs_eq_natAbs] at hm
  have hh := Nat.size_le_size
    (show (iterate n a z i).natAbs ≤ (box (n+1) a).natAbs by omega)
  simp only [width,length_intBits]
  omega

def refineExpr (p : Vector G (n+1) a) (z : Expr G f) :
    Expr G (fun x => refineRoot n (a x) (f x)) :=
  let v := fun x => iterate n (a x) (f x)
  p.limit.repeat (v := v) (p.limit.clamp z) (fun _ _ => iter_width _ _ _ _) fun k =>
    (p.lift k v).updateExpr (p.limit.current k v fun _ _ => iter_width _ _ _ _)

end Vector

/-- A list of expressions of statically determined length. -/
structure Term (G : Context α) where
  val : α → ℤ
  program : Expr G val

structure Batch (G : Context α) (F : α → List ℤ) where
  items : List (Term G)
  values : ∀ x, items.map (fun t => t.val x) = F x

namespace Batch
variable {F : α → List ℤ}

def nil (G : Context α) : Batch G (fun _ => []) := ⟨[],fun _ => rfl⟩

def cons (p : Expr G f) (q : Batch G F) : Batch G (fun x => f x :: F x) :=
  ⟨⟨f,p⟩ :: q.items,by intro x; simp [q.values]⟩

def flat (p : Batch G F) (H : α → ℤ → List ℤ)
    (q : ∀ t : Term G, Batch G (fun x => H x (t.val x))) :
    Batch G (fun x => (F x).flatMap (H x)) where
  items := p.items.flatMap (fun t => (q t).items)
  values x := by
    rw [← p.values x,List.map_flatMap,List.flatMap_map]
    exact List.flatMap_congr (fun t _ => (q t).values x)

def map (p : Batch G F) (H : α → ℤ → ℤ)
    (q : ∀ t : Term G, Expr G (fun x => H x (t.val x))) :
    Batch G (fun x => (F x).map (H x)) where
  items := p.items.map (fun t => ⟨_,q t⟩)
  values x := by rw [← p.values x,List.map_map,List.map_map]; rfl

def tabulate (G : Context α) (l : List β) (H : α → β → ℤ)
    (q : ∀ j, Expr G (fun x => H x j)) : Batch G (fun x => l.map (H x)) where
  items := l.map (fun j => ⟨_,q j⟩)
  values _ := by rw [List.map_map]; rfl

def concat (G : Context α) (l : List β) (H : α → β → List ℤ)
    (q : ∀ j, Batch G (fun x => H x j)) : Batch G (fun x => l.flatMap (H x)) where
  items := l.flatMap (fun j => (q j).items)
  values x := by
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun j _ => (q j).values x)

end Batch

namespace Vector
variable {n : ℕ} {a : α → Coeff} {c s : α → ℤ}

def sampleExpr (p : Vector G n a) (z : Expr G c) :
    Batch G (fun x => samples n (a x) (c x)) :=
  Batch.concat G (powers n) (fun x ij =>
    (multipliers (sampleDepth n)).map (sample n (weight (translate n (a x) (c x)) ij)))
    fun ij => Batch.tabulate G _ (fun x => sample n (weight (translate n (a x) (c x)) ij))
      fun m => (Expr.const _ 1).add
        (((Expr.const _ m).mul (p.weightExpr z ij)).div (Expr.const _ (mesh n)))

def upperExpr (p : Vector G n a) (z : Expr G c) (d : Expr G s) (t : Expr G f) :
    Expr G (fun x => trial (box n (a x)) (cross n (a x) (c x) (s x)) (f x)) :=
  let y := (Expr.const G 3).max t
  (p.crossExpr z d y).ifNonpos y p.limit

def minimum (p : Vector G n a) (z : Expr G c) (d : Expr G s) :
    (ts : List (Term G)) → Expr G (fun x => first (box n (a x))
      (cross n (a x) (c x) (s x)) (ts.map fun t => t.val x))
  | [] => p.limit
  | t::ts => (p.upperExpr z d t.program).least (minimum p z d ts)

def firstExpr (p : Vector G n a) (z : Expr G c) (d : Expr G s) :
    Expr G (fun x => first (box n (a x)) (cross n (a x) (c x) (s x)) (samples n (a x) (c x))) :=
  let qs := p.sampleExpr z
  (p.minimum z d qs.items).congr (by intro x; rw [qs.values])

theorem bisect_eq (f : ℤ → ℤ) (u : ℤ) (k : ℕ) :
    bisect f u k = (halve f)^[k] (3,u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bisect,ih,Function.iterate_succ_apply']

/-- Bind the endpoints at each level so that the bisection code and
the number of calls to the preceding level grow only linearly in k. -/
def descend (k : ℕ) {H : Context α} {l u : α → ℤ}
    (p : Vector H n a) (z : Expr H c) (d : Expr H s) (lo : Expr H l) (hi : Expr H u) :
    Expr H (fun x => ((halve (cross n (a x) (c x) (s x)))^[k] (l x,u x)).1) :=
  match k with
  | 0 => lo
  | k+1 =>
    lo.bind fun i =>
      let up := hi.weaken i l
      up.bind fun j =>
        let P := (p.weaken i l).weaken j u
        let C := (z.weaken i l).weaken j u
        let D := (d.weaken i l).weaken j u
        let L := (lo.bound i).weaken j u
        let U := up.bound j
        let m := (L.add U).div (Expr.const _ 2)
        let t := P.crossExpr C D m
        (descend k P C D (t.ifNonpos L m) (t.ifNonpos m U)).congr (by
          intro x
          rw [Function.iterate_succ_apply]
          simp only [halve]
          split <;> rfl)

def startExpr (p : Vector G (n+1) a) (z : Expr G c) (d : Expr G s) :
    Expr G (fun x => start n (a x) (c x) (s x)) :=
  z.bind fun i =>
    let P := p.weaken i c
    let C := z.bound i
    let D := d.weaken i c
    let v := P.firstExpr C D
    (C.add (D.mul (descend (fuel n) P C D (Expr.const _ 3) v))).congr
      (by intro x; simp only [start,bisect_eq])

def expandExpr (p : Vector G (n+1) a) (z : Expr G c) :
    Batch G (fun x => expand n (a x) (c x)) :=
  let l := p.startExpr z (Expr.const _ (-1))
  let r := p.startExpr z (Expr.const _ 1)
  Batch.cons z <| Batch.cons (z.sub (Expr.const _ 2)) <|
    Batch.cons (z.add (Expr.const _ 2)) <| Batch.cons l <| Batch.cons r <|
    Batch.cons (p.refineExpr l) <| Batch.cons (p.refineExpr r) <| Batch.nil _

def centerExpr (d : ℕ) {a : α → Coeff} (p : Vector G (d+1) a) :
    Batch G (fun x => centers d (a x)) :=
  match d with
  | 0 => Batch.cons (Expr.const _ 0) (Batch.nil _)
  | d+1 =>
    (centerExpr d p.derivative).flat (fun x => expand (d+1) (a x)) fun t =>
      p.expandExpr t.program

def cellsExpr (z : Expr G c) : Batch G (fun x => cells (c x)) :=
  Batch.cons (z.sub (Expr.const _ 2)) <| Batch.cons (z.sub (Expr.const _ 1)) <|
    Batch.cons z <| Batch.cons (z.add (Expr.const _ 1)) (Batch.nil _)

def outputExpr (p : Vector G (n+1) a) : Batch G (fun x => output n (a x)) :=
  let cells' := (centerExpr n p).flat (fun _ => cells) fun t => cellsExpr t.program
  let top := (heightExpr (n+1) p).add (Expr.const _ 2)
  cells'.map (fun x => clip (height (n+1) (a x)+2)) fun t =>
    top.clamp t.program

end Vector

/-! ### Self-delimiting output in register 0 -/

def wrapBit (i : ℕ) (b : Bool) := pop i ;; push 0 b ;; push 0 true

def wrapLoop (i : ℕ) := loop i (.branch i .skip (wrapBit i false) (wrapBit i true))

theorem wrap_runs (i : ℕ) (hi : i ≠ 0) (σ : Store) (xs ys tail : List Bool) :
    Runs (wrapLoop i) (two σ i 0 xs (Code.wrap ys ++ tail)) (5*xs.length+1)
      (two σ i 0 [] (Code.wrap (xs.reverse ++ ys) ++ tail)) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.mul_zero,Nat.zero_add]
    exact Runs.done (by simp [two,hi])
  | cons b xs ih =>
    let s := two σ i 0 (b::xs) (Code.wrap ys ++ tail)
    have hh : s i = b::xs := by simp [s,two,hi]
    have h : Runs (branch i .skip (wrapBit i false) (wrapBit i true)) s 4
        (two σ i 0 xs (Code.wrap (b::ys) ++ tail)) := by
      refine Runs.branch (T := 3) ?_
      rw [hh]
      have hp := (Runs.pop (σ := s) (r := i)).seq ((Runs.push (r := 0) (a := b)).seq
        (Runs.push (r := 0) (a := true)))
      rw [hh,List.tail_cons,update_of_ne hi.symm,update_self,update_idem] at hp
      have hq : update (update s i xs) 0 (true::b::s 0) =
          two σ i 0 xs (Code.wrap (b::ys) ++ tail) := by
        simp [s,two,Code.wrap,update_comm hi.symm]
      cases b <;> exact hp.congr hq
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (Runs.again (by rw [hh]; simp) h (ih (b::ys))).mono (by
      rw [List.length_cons]; omega)

def emit (k : ℕ) :=
  drain k (k+1) ;; push 0 false ;; wrapLoop (k+1) ;; push 0 true

theorem emit_runs (k : ℕ) (hk : 0 < k) (σ : Store) (hf : Free k σ) (z : ℤ) :
    Runs (emit k) (update σ k (intBits z)) (9*width z+4)
      (update σ 0 (true::(Code.wrap (intBits z) ++ σ 0))) := by
  have h₁ := drain_runs (a := k) (b := k+1) (by omega) (update σ k (intBits z))
  have hz : update σ k [] = σ := by rw [← hf k le_rfl,update_eq_self]
  rw [update_self,update_idem,hz,update_of_ne (by omega : k+1 ≠ k),
    hf _ (by omega),List.append_nil] at h₁
  have h₂ := Runs.push (σ := update σ (k+1) (intBits z).reverse) (r := 0) (a := false)
  rw [update_of_ne (by omega : 0 ≠ k+1)] at h₂
  have h₃ := wrap_runs (k+1) (by omega) σ (intBits z).reverse [] (σ 0)
  have he : update σ (k+1) [] = σ := by rw [← hf _ (by omega : k ≤ k+1),update_eq_self]
  rw [two,two,he,List.reverse_reverse,List.append_nil,List.length_reverse] at h₃
  have h₄ := h₃.seq (Runs.push (r := 0) (a := true))
  rw [update_self,update_idem] at h₄
  exact (h₁.seq (h₂.seq h₄)).mono (by unfold width; omega)

def write (G : Context α) : List (Term G) → Cmd
  | [] => push 0 false
  | t::ts => write G ts ;; t.program.code G.base ;; emit G.base

theorem write_runs (G : Context α) (hG : 0 < G.base)
    (hout : ∀ x σ w, G.valid x σ → G.valid x (update σ 0 w)) (ts : List (Term G)) :
    ∃ B : Budget, ∀ x σ, G.valid x σ → Free G.base σ → σ 0 = [] →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (G.L x) ∧ Runs (write G ts) σ t
        (update σ 0 (Code.listBits signedCode (ts.map fun y => y.val x))) := by
  induction ts with
  | nil =>
    refine ⟨Budget.unit,fun x σ _ _ h => ⟨1,?_,?_⟩⟩
    · rw [Budget.soft_unit]; exact_mod_cast G.positive x
    · exact Runs.push.congr (by simp [h,Code.listBits])
  | cons y ys ih =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := y.program.runs G.base le_rfl
    obtain ⟨B,hB⟩ := ((y.program.size.scale 9).add (Linear.const G 4)).time
    refine ⟨P.join (Q.join B),fun x σ hv hf h₀ => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hP x σ hv hf h₀
    let tail := Code.listBits signedCode (ys.map fun z => z.val x)
    have hv' := hout x σ tail hv
    have hf' : Free G.base (update σ 0 tail) := by
      intro i hi
      rw [update_of_ne (by omega : i ≠ 0),hf i hi]
    obtain ⟨u,hu,hu'⟩ := hQ x _ hv' hf'
    have hh := emit_runs _ hG _ hf' (y.val x)
    rw [update_self,update_idem] at hh
    refine ⟨_,?_,ht'.seq (hu'.seq hh)⟩
    rw [Nat.cast_add,Nat.cast_add]
    exact (add_le_add ht ((add_le_add hu (hB x)).trans
      (Q.soft_add_le B _))).trans (P.soft_add_le _ _)

theorem coeff_width (p : List ℤ) (i : ℕ) : (coeffs p i).natAbs.size ≤ tau p := by
  induction p generalizing i with
  | nil => simp [coeffs,tau]
  | cons z p ih =>
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact (ih i).trans (le_max_right _ _)

theorem positive_tau (p : List ℤ) (hp : realPoly p ≠ 0) : 1 ≤ tau p := by
  by_contra! h
  apply hp
  ext i
  rw [real_coeff,coeff_zero]
  have he : coeffs p i = 0 := by
    have h₁ := coeff_width p i
    by_contra hn
    have h₂ := Nat.size_pos.mpr (Int.natAbs_pos.mpr hn)
    omega
  exact_mod_cast he

/-- Stack zero is reserved for the self-delimiting list. There are d+1
signed coefficient words, including any high zero padding. -/
def context (d : ℕ) (M : Division.FastMultiply := Division.fastMultiply)
    (F : FloorImpl := Bridge.floor M) : Context (List ℤ) where
  product := M
  divide := F
  L p := Max.max 1 (tau p)
  positive _ := le_max_left _ _
  base := d+2
  valid p σ := ∀ i < d+1, σ (i+1) = intBits (coeffs p i)
  frame := by
    intro p σ τ hv h i hi
    exact (h _ (by omega)).trans (hv i hi)

def input (d : ℕ) (p : List ℤ) : Store
  | 0 => []
  | i+1 => if i < d+1 then intBits (coeffs p i) else []

def inputs (d : ℕ) (M : Division.FastMultiply := Division.fastMultiply)
    (F : FloorImpl := Bridge.floor M) : Vector (context d M F) (d+1) coeffs where
  get i hi := Expr.read _ _ (i+1) (by simp [context]; omega)
    (fun _ _ hv => hv i hi) (by
      refine ⟨2,fun p => ?_⟩
      simp only [width,length_intBits,context]
      have := coeff_width p i
      omega)

/-- One deterministic finite command for the entire degree class. -/
def program (d : ℕ) := write (context d) (inputs d).outputExpr.items

theorem program_runs (d : ℕ) :
    ∃ B : Budget, ∀ p : List ℤ, realPoly p ≠ 0 →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (tau p) ∧
        Runs (program d) (input d p) t
          (update (input d p) 0 ((Code.list signedCode).enc (indices d p))) := by
  let vs := (inputs d).outputExpr
  have hout : ∀ p σ w, (context d).valid p σ → (context d).valid p (update σ 0 w) := by
    intro p σ w hv i hi
    rw [update_of_ne (by omega : i+1 ≠ 0),hv i hi]
  obtain ⟨B,hB⟩ := write_runs (context d) (by simp [context]) hout vs.items
  refine ⟨B,fun p hp => ?_⟩
  have hv : (context d).valid p (input d p) := by
    intro i hi
    simp [input,hi]
  have hf : Free (context d).base (input d p) := by
    intro r hr
    change d+2 ≤ r at hr
    cases r with
    | zero => rfl
    | succ r => simp [input,show ¬ r < d+1 by omega]
  obtain ⟨t,ht,hr⟩ := hB p _ hv hf rfl
  rw [vs.values] at hr
  exact ⟨t,by simpa [context,max_eq_right (positive_tau p hp)] using ht,hr⟩

theorem input_width (d : ℕ) (p : List ℤ) (hp : realPoly p ≠ 0) :
    ∑ i ∈ Finset.range (d+1), (input d p (i+1)).length ≤ (d+1)*(tau p+1) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (d+1), (tau p + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [input,ite_eq_left (Finset.mem_range.mp hi),length_intBits]
      have := positive_tau p hp
      have := coeff_width p i
      omega
    _ = _ := by simp

theorem program_affordable (d : ℕ) :
    Cmd.Affordable (program d)
      (fun p : {p : List ℤ // realPoly p ≠ 0} => tau p.val) (fun _ => 1)
      (fun p => input d p.val)
      (fun p => update (input d p.val) 0 ((Code.list signedCode).enc (indices d p.val))) := by
  obtain ⟨B,hB⟩ := program_runs d
  refine ⟨0,B,fun p => ?_⟩
  obtain ⟨t,ht,hr⟩ := hB p.val p.property
  refine ⟨t,?_,hr⟩
  rw [pow_zero,one_mul]
  exact ht.trans (B.soft_mono (Nat.le_add_right _ _))

/-- Section 9.10: choose the program and budget before the coefficients.
Intervals are represented by their integer left endpoints. A single run
includes preparation, all derivative levels, refinement, and output. -/
theorem full_spec (d : ℕ) :
    ∃ (c : Cmd) (B : Budget), ∀ p : List ℤ, realPoly p ≠ 0 →
      (realPoly p).natDegree ≤ d →
      ∃ (t : ℕ) (js : List ℤ), (t:ℝ) ≤ B.soft (tau p) ∧
        (c.toRun (input d p) (Code.list signedCode)).leaf [] = some ⟨js,t,0⟩ ∧
        js.length = 7^d * 4 ∧
        ((Code.list signedCode).enc js).length ≤ 7^d * 4 * (2*tau p+8) + 1 ∧
        (∀ j ∈ js, (intBits j).length ≤ tau p + 3) ∧
        (∀ I ∈ js.map cell, I.hi - I.lo = 1) ∧
        ∀ x : ℝ, (realPoly p).eval x = 0 →
          ∃ I ∈ js.map cell, I.Contains x := by
  obtain ⟨B,hB⟩ := program_runs d
  refine ⟨program d,B,fun p hp hd => ?_⟩
  obtain ⟨T,hT,hr⟩ := hB p hp
  obtain ⟨t,ht,hleaf⟩ := hr.leaf (E := Code.list signedCode) (x := indices d p) (update_self ..)
  obtain ⟨hl,hs,hc⟩ := spec d p hp hd
  exact ⟨t,indices d p,(Nat.cast_le.mpr ht).trans hT,hleaf,hl,hs,bits d p,hc⟩

end Fast.Machine

/-! ## Reducing the list to at most the actual degree

We need only the upper-bound direction of the Fourier variation test.
Give each derivative the sign just to the right at zeros, by continuing
down the chain. A half-open cell (j,j+1] is retained when the number of
variations drops, and duplicate grid indices are removed. -/
namespace Fast.Thin

noncomputable def signAt (v s : ℝ) := if v < 0 then (-1:ℝ) else if 0 < v then 1 else s

noncomputable def dir : ℕ → Coeff → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, a, x => signAt ((dense (n+1) a).eval x) (dir n (diff a) x)

noncomputable def inc (v s : ℝ) : ℕ := if v*s < 0 then 1 else 0

noncomputable def rank : ℕ → Coeff → ℝ → ℕ
  | 0, _, _ => 0
  | n+1, a, x => rank n (diff a) x + inc ((dense (n+1) a).eval x) (dir n (diff a) x)

theorem dir_zero (n : ℕ) (a : Coeff) (h : dense n a = 0) (x : ℝ) : dir n a x = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hd : dense n (diff a) = 0 := by simp [diff_dense,h]
    simp [dir,h,signAt,ih _ hd]

theorem dir_nonzero (n : ℕ) (a : Coeff) (h : dense n a ≠ 0) (x : ℝ) :
    dir n a x = -1 ∨ dir n a x = 1 := by
  induction n generalizing a with
  | zero => exact (h (by simp [dense])).elim
  | succ n ih =>
    rw [dir,signAt]
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    apply ih
    exact nonconstant (x := x) h (by linarith)

theorem dir_agrees (n : ℕ) (a : Coeff) (x : ℝ)
    (h : (dense n a).eval x ≠ 0) : 0 < (dense n a).eval x * dir n a x := by
  cases n with
  | zero => exact (h (by simp [dense])).elim
  | succ n =>
    rcases lt_or_gt_of_ne h with hl|hl
    · simp [dir,signAt,hl]
    · simp [dir,signAt,hl,hl.not_gt]

theorem rank_bound (n : ℕ) (a : Coeff) (x : ℝ) :
    rank n a x ≤ (dense n a).natDegree := by
  induction n generalizing a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [rank]
    have hh := ih (diff a)
    rw [diff_dense,natDegree_derivative] at hh
    by_cases hd : dense n (diff a) = 0
    · rw [dir_zero n _ hd x]
      simp [inc]
      omega
    · rw [diff_dense,derivative_eq_zero] at hd
      unfold inc
      split <;> omega

theorem sign_flip (v s : ℝ) (hs : s = -1 ∨ s = 1) :
    (-1:ℝ)^(inc v s) * signAt v s = s := by
  rcases hs with rfl|rfl <;> unfold inc signAt <;> split_ifs <;> norm_num <;> linarith

theorem const_eval {n : ℕ} {a : Coeff} (hd : dense n (diff a) = 0) (x y : ℝ) :
    (dense (n+1) a).eval x = (dense (n+1) a).eval y := by
  rw [diff_dense] at hd
  rw [eq_C_of_derivative_eq_zero hd,eval_C,eval_C]

theorem parity (n : ℕ) (a : Coeff) (x y : ℝ) :
    (-1:ℝ)^(rank n a x) * dir n a x = (-1:ℝ)^(rank n a y) * dir n a y := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [rank,dir,pow_add,mul_assoc]
    by_cases hd : dense n (diff a) = 0
    · have hz (w : ℝ) : rank n (diff a) w = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [hd] using rank_bound n (diff a) w)
      rw [hz x,hz y,dir_zero n _ hd x,dir_zero n _ hd y,const_eval hd x y]
    rw [sign_flip _ _ (dir_nonzero n _ hd x),sign_flip _ _ (dir_nonzero n _ hd y)]
    exact ih _

theorem dir_of_rank {n : ℕ} {a : Coeff} {x y : ℝ}
    (h : rank n a x = rank n a y) : dir n a x = dir n a y := by
  have hh := parity n a x y
  rw [h] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) hh

theorem rank_order (n : ℕ) (a : Coeff) (x y : ℝ) (hxy : x < y) :
    rank n a y ≤ rank n a x ∧
    (dense n a ≠ 0 → (dense n a).eval y = 0 → rank n a y < rank n a x) := by
  induction n generalizing a x y with
  | zero => exact ⟨le_rfl,fun hp => (hp (by simp [dense])).elim⟩
  | succ n ih =>
    have h := (ih (diff a) x y hxy).1
    rw [rank,rank]
    by_cases hd : dense n (diff a) = 0
    · rw [dir_zero _ _ hd x,dir_zero _ _ hd y]
      refine ⟨by simpa [inc] using h,fun hp he => (nonconstant hp he hd).elim⟩
    rcases h.lt_or_eq with hlt|heq
    · refine ⟨?_,?_⟩
      · unfold inc; split_ifs <;> omega
      · intro _ he
        rw [he]
        simp only [inc,zero_mul,lt_self_iff_false,ite_false,add_zero]
        omega
    let p := dense (n+1) a
    obtain ⟨c,hc,hm⟩ := exists_hasDerivAt_eq_slope (fun z => p.eval z)
      (fun z => p.derivative.eval z) hxy p.continuous.continuousOn (fun z _ => p.hasDerivAt z)
    have hh := ih (diff a) x c hc.1
    have hc' := (ih (diff a) c y hc.2).1
    have he : rank n (diff a) c = rank n (diff a) x := by omega
    have hne : (dense n (diff a)).eval c ≠ 0 :=
      fun h₀ => (hh.2 hd h₀).ne he
    have hpos := dir_agrees n (diff a) c hne
    rw [diff_dense] at hpos
    have ht : (dense (n+1) a).eval x * dir n (diff a) c <
        (dense (n+1) a).eval y * dir n (diff a) c := by
      have hl := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hm
      change p.derivative.eval c * (y-x) = p.eval y - p.eval x at hl
      change 0 < p.derivative.eval c * dir n (diff a) c at hpos
      change p.eval x * _ < p.eval y * _
      rw [← sub_pos,← sub_mul,← hl,mul_right_comm]
      exact mul_pos hpos (sub_pos.mpr hxy)
    rw [dir_of_rank heq,← dir_of_rank he,heq]
    refine ⟨?_,?_⟩
    · unfold inc
      split_ifs <;> first | omega | linarith
    · intro _ hy
      have hn : (dense (n+1) a).eval x * dir n (diff a) c < 0 := by
        simpa only [hy,zero_mul] using ht
      simp [inc,hy,hn]

theorem rank_antitone (n : ℕ) (a : Coeff) : Antitone (rank n a) := by
  intro x y h
  rcases h.lt_or_eq with h|rfl
  · exact (rank_order n a x y h).1
  · exact le_rfl

/-- Evaluation on the grid uses integers only. -/
def signZ : ℕ → Coeff → ℤ → ℤ
  | 0, _, _ => 0
  | n+1, a, j =>
    let v := valueAt (n+1) a j
    if v < 0 then -1 else if -v < 0 then 1 else signZ n (diff a) j

def rankZ : ℕ → Coeff → ℤ → ℤ
  | 0, _, _ => 0
  | n+1, a, j => rankZ n (diff a) j +
      if valueAt (n+1) a j * signZ n (diff a) j < 0 then 1 else 0

theorem signZ_eq (n : ℕ) (a : Coeff) (j : ℤ) :
    (signZ n a j : ℝ) = dir n a j := by
  induction n generalizing a with
  | zero => simp [signZ,dir]
  | succ n ih =>
    rw [signZ,dir,signAt,← value_eval,← ih]
    push_cast
    simp

theorem rankZ_eq (n : ℕ) (a : Coeff) (j : ℤ) :
    rankZ n a j = rank n a j := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h : valueAt (n+1) a j * signZ n (diff a) j < 0 ↔
        (dense (n+1) a).eval (j:ℝ) * dir n (diff a) j < 0 := by
      rw [← value_eval,← signZ_eq]
      exact_mod_cast Iff.rfl
    simp [rankZ,rank,inc,ih,h]

def changeAt (n : ℕ) (a : Coeff) (j : ℤ) := rankZ n a (j+1) - rankZ n a j

theorem changeAt_iff (n : ℕ) (a : Coeff) (j : ℤ) :
    changeAt n a j < 0 ↔ rank n a (j+1) < rank n a j := by
  rw [changeAt,sub_neg,rankZ_eq,rankZ_eq]
  simp

def filterCells (n : ℕ) (a : Coeff) (js : List ℤ) :=
  js.dedup.filter fun j => decide (changeAt n a j < 0)

theorem filter_mem (n : ℕ) (a : Coeff) (js : List ℤ) (j : ℤ) :
    j ∈ filterCells n a js ↔ j ∈ js ∧ rank n a (j+1) < rank n a j := by
  simp [filterCells,changeAt_iff]

theorem filter_length (n : ℕ) (a : Coeff) (js : List ℤ) :
    (filterCells n a js).length ≤ (dense n a).natDegree := by
  let l := filterCells n a js
  have hn : l.Nodup := (List.nodup_dedup js).filter _
  rw [← List.toFinset_card_of_nodup hn,← Finset.card_range (dense n a).natDegree]
  apply Finset.card_le_card_of_injOn (fun j : ℤ => rank n a ((j:ℝ)+1))
  · intro j hj
    exact Finset.mem_range.mpr
      (((filter_mem n a js j).mp (List.mem_toFinset.mp hj)).2.trans_le (rank_bound _ _ _))
  intro i hi j hj he
  have hi' := List.mem_toFinset.mp hi
  have hj' := List.mem_toFinset.mp hj
  change rank n a ((i:ℝ)+1) = rank n a ((j:ℝ)+1) at he
  rcases lt_trichotomy i j with h|h|h
  · have hl := (rank_antitone n a (show (i:ℝ)+1 ≤ j by
      exact_mod_cast (show i+1 ≤ j by omega)))
    have ht := ((filter_mem n a js j).mp hj').2
    omega
  · exact h
  · have hl := (rank_antitone n a (show (j:ℝ)+1 ≤ i by
      exact_mod_cast (show j+1 ≤ i by omega)))
    have ht := ((filter_mem n a js i).mp hi').2
    omega

/-- When x coincides with a left endpoint, the preceding grid cell
is needed for the test on (j,j+1]. -/
def grid (d : ℕ) (a : Coeff) : List ℤ := (output d a).flatMap fun j => [j-1,j]

def trimmed (d : ℕ) (a : Coeff) := filterCells (d+1) a (grid d a)

def indices (d : ℕ) (p : List ℤ) := trimmed d (coeffs p)

theorem hits (d : ℕ) (a : Coeff) (hp : dense (d+1) a ≠ 0)
    (x : ℝ) (he : (dense (d+1) a).eval x = 0) :
    ∃ j ∈ trimmed d a, (j:ℝ) < x ∧ x ≤ j+1 := by
  obtain ⟨i,hi,hl,hu⟩ := output_hits d a hp x he
  obtain ⟨j,hj,hx,hy⟩ : ∃ j ∈ grid d a, (j:ℝ) < x ∧ x ≤ j+1 := by
    rcases hl.lt_or_eq with h|h
    · exact ⟨i,List.mem_flatMap.mpr ⟨i,hi,by simp⟩,h,hu⟩
    · refine ⟨i-1,List.mem_flatMap.mpr ⟨i,hi,by simp⟩,?_⟩
      push_cast
      constructor <;> linarith
  have hv := (rank_order (d+1) a j x hx).2 hp he
  have hm := (rank_antitone _ a hy).trans_lt hv
  exact ⟨j,(filter_mem _ _ _ _).mpr ⟨hj,hm⟩,hx,hy⟩

theorem bits (d : ℕ) (p : List ℤ) (hp : realPoly p ≠ 0) (z : ℤ) (hz : z ∈ indices d p) :
    (intBits z).length ≤ tau p + 3 := by
  have hg : z ∈ grid d (coeffs p) := ((filter_mem _ _ _ _).mp hz).1
  obtain ⟨i,hi,hz'⟩ := List.mem_flatMap.mp hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨h₁,_,h₂⟩ := height_spec (d+1) (coeffs p)
  have hh : height (d+1) (coeffs p) ≤ (2:ℤ)^tau p := by
    refine h₂ _ (by positivity) fun i _ => ?_
    rw [Int.abs_eq_natAbs]
    exact_mod_cast tau_fits p i
  have hl := clip_bound (height (d+1) (coeffs p)+2) j (by omega)
  have hu : |z| < (2:ℤ)^(tau p+2) := by
    rw [pow_add]
    have ht : 2 ≤ (2:ℤ)^tau p := by
      simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (Machine.positive_tau _ hp)
    rw [abs_lt]
    rw [abs_le] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
    omega
  rw [Int.abs_eq_natAbs] at hu
  have hm : z.natAbs.size ≤ tau p+2 := Nat.size_le.mpr (by exact_mod_cast hu)
  rw [length_intBits]
  omega

theorem spec (d : ℕ) (p : List ℤ) (hp : realPoly p ≠ 0)
    (hd : (realPoly p).natDegree ≤ d) :
    (indices d p).Nodup ∧
    (indices d p).length ≤ (realPoly p).natDegree ∧
    ((Code.list signedCode).enc (indices d p)).length ≤ (realPoly p).natDegree * (2*tau p+8) + 1 ∧
    (∀ I ∈ (indices d p).map cell, I.hi - I.lo = 1) ∧
    ∀ x : ℝ, (realPoly p).eval x = 0 →
      ∃ j ∈ indices d p, (j:ℝ) < x ∧ x ≤ j+1 := by
  have hl : (indices d p).length ≤ (realPoly p).natDegree := by
    rw [← dense_real d p hd]
    exact filter_length _ _ _
  refine ⟨(List.nodup_dedup _).filter _,hl,?_,?_,?_⟩
  · exact (signed_list_size _ _ (bits d p hp)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hl) _)
  · intro I hi
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp [cell]
  intro x he
  rw [← dense_real d p hd] at hp he
  exact hits d _ hp x he

theorem cover_spec (d : ℕ) (p : List ℤ) (hp : realPoly p ≠ 0)
    (hd : (realPoly p).natDegree ≤ d) (x : ℝ) (he : (realPoly p).eval x = 0) :
    ∃ I ∈ (indices d p).map cell, I.Contains x := by
  obtain ⟨j,hj,hx,hy⟩ := (spec d p hp hd).2.2.2.2 x he
  exact ⟨cell j,List.mem_map.mpr ⟨j,hj,rfl⟩,by
    simpa [cell,Interval.Contains] using And.intro hx.le hy⟩

end Fast.Thin

namespace Fast.Machine
open Cmd Function
variable {α : Type} {G : Context α} {f g : α → ℤ}

/-! ### Cache a whole family before testing for duplicates

Each candidate is computed once. The following commands store the
result words in a consecutive block and reclaim it after output. -/

def fill : ℕ → Store → List ℤ → Store
  | _, σ, [] => σ
  | k, σ, z::zs => fill (k+1) (update σ k (intBits z)) zs

theorem fill_low (k : ℕ) (σ : Store) (l : List ℤ) (i : ℕ) (hi : i < k) :
    fill k σ l i = σ i := by
  induction l generalizing k σ with
  | nil => rfl
  | cons a l ih =>
    rw [fill,ih _ _ (by omega),update_of_ne hi.ne]

theorem fill_slot (k : ℕ) (σ : Store) (l : List ℤ) (i : ℕ) (hi : i < l.length) :
    fill k σ l (k+i) = intBits l[i] := by
  induction l generalizing k σ i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      rw [fill,fill_low _ _ _ _ (by omega),Nat.add_zero,update_self,List.getElem_cons_zero]
    | succ i =>
      rw [fill,List.getElem_cons_succ,show k+i.succ=k+1+i by omega,ih]

theorem fill_free (k : ℕ) (σ : Store) (l : List ℤ) (hf : Free k σ) :
    Free (k+l.length) (fill k σ l) := by
  induction l generalizing k σ with
  | nil => exact hf
  | cons a l ih =>
    rw [fill,List.length_cons,show k+(l.length+1)=k+1+l.length by omega]
    exact ih _ _ (hf.put le_rfl _)

theorem fill_zero (k : ℕ) (σ : Store) (l : List ℤ) (hk : 0 < k) (w : List Bool) :
    update (fill k σ l) 0 w = fill k (update σ 0 w) l := by
  induction l generalizing k σ with
  | nil => rfl
  | cons a l ih => rw [fill,fill,ih _ _ (by omega),update_comm hk.ne']

def assign : ℕ → List (Term G) → Cmd
  | _, [] => .skip
  | k, t::ts => t.program.code k ;; assign (k+1) ts

def discard : ℕ → ℕ → Cmd
  | _, 0 => .skip
  | k, n+1 => discard (k+1) n ;; clear k

theorem cache_runs (k : ℕ) (hk : G.base ≤ k) (ts : List (Term G)) :
    ∃ B : Budget, ∀ x σ, G.valid x σ → Free k σ →
      let u := fill k σ (ts.map fun t => t.val x)
      ∃ t v : ℕ, ((t+v:ℕ):ℝ) ≤ B.soft (G.L x) ∧
        Runs (assign k ts) σ t u ∧ Runs (discard k ts.length) u v σ := by
  induction ts generalizing k with
  | nil =>
    exact ⟨Budget.unit,fun x σ _ _ => ⟨0,0,by simp,Runs.skip,Runs.skip⟩⟩
  | cons y ys ih =>
    obtain ⟨P,hp⟩ := y.program.runs k hk
    obtain ⟨Q,hq⟩ := ih (k+1) (by omega)
    obtain ⟨D,hd⟩ := ((y.program.size.scale 2).add (Linear.const G 1)).time
    refine ⟨P.join (Q.join D),fun x σ hv hf => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hp x σ hv hf
    obtain ⟨u,v,huv,hu,hv'⟩ := hq x _
      (Context.put hv hk (intBits (y.val x))) (hf.put le_rfl _)
    have hc := clear_runs k (update σ k (intBits (y.val x)))
    rw [update_self,update_idem,← hf k le_rfl,update_eq_self] at hc
    refine ⟨_,_,?_,ht'.seq hu,hv'.seq hc⟩
    have hh := (add_le_add ht ((add_le_add huv (hd x)).trans
      (Q.soft_add_le D _))).trans (P.soft_add_le _ _)
    unfold width at hh
    push_cast at hh ⊢
    linarith

def cached (G : Context α) (ts : List (Term G)) : Context α where
  product := G.product
  divide := G.divide
  L := G.L
  positive := G.positive
  base := G.base+ts.length
  valid x σ := G.valid x σ ∧ ∀ i (hi : i < ts.length),
    σ (G.base+i) = intBits (ts[i].val x)
  frame := by
    intro x σ τ h hv
    refine ⟨G.frame h.1 (fun i hi => hv i (by omega)),?_⟩
    intro i hi
    exact (hv _ (by omega)).trans (h.2 i hi)

def Expr.cachedLift (p : Expr G f) (ts : List (Term G)) : Expr (cached G ts) f where
  code := p.code
  size := p.size
  runs k hk := by
    obtain ⟨B,h⟩ := p.runs k ((Nat.le_add_right _ _).trans hk)
    exact ⟨B,fun x σ hv => h x σ hv.1⟩

def fromCache (ts : List (Term G)) : Batch (cached G ts) (fun x => ts.map fun t => t.val x) where
  items := List.ofFn fun i : Fin ts.length =>
    ⟨ts[i.val].val,Expr.read _ _ (G.base+i.val) (by simp [cached])
      (fun _ _ hv => hv.2 i.val i.isLt) ts[i.val].program.size⟩
  values x := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp

/-- A negative tag writes the current cell, a nonnegative tag skips it. -/
def maybe (p : Expr G f) (q : Expr G g) : Cmd :=
  let k := G.base
  p.code k ;; branch k skip (clear k) (clear k ;; q.code k ;; emit k)

def tagged (test z : ℤ) (w : List Bool) : List Bool :=
  if test < 0 then true :: (Code.wrap (intBits z) ++ w) else w

theorem maybe_runs (p : Expr G f) (q : Expr G g) (hk : 0 < G.base) :
    ∃ B : Budget, ∀ x σ, G.valid x σ → Free G.base σ →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (G.L x) ∧
        Runs (maybe p q) σ t (update σ 0 (tagged (f x) (g x) (σ 0))) := by
  let k := G.base
  obtain ⟨P,hp⟩ := p.runs k le_rfl
  obtain ⟨Q,hq⟩ := q.runs k le_rfl
  obtain ⟨D,hd⟩ := (((p.size.scale 2).add (Linear.const G 2)).add
    ((q.size.scale 9).add (Linear.const G 4))).time
  refine ⟨P.join (Q.join D),fun x σ hv hf => ?_⟩
  obtain ⟨t,ht,ht'⟩ := hp x σ hv hf
  obtain ⟨u,hu,hu'⟩ := hq x σ hv hf
  let T := 2*width (f x)+1+(u+(9*width (g x)+4))
  have hc := clear_runs k (update σ k (intBits (f x)))
  rw [update_self,update_idem,← hf k le_rfl,update_eq_self] at hc
  refine ⟨t+(T+1),?_,ht'.seq (Runs.branch (T := T) ?_)⟩
  · have hh := (add_le_add ht ((add_le_add hu (hd x)).trans
      (Q.soft_add_le D _))).trans (P.soft_add_le _ _)
    unfold T
    push_cast at hh ⊢
    linarith
  rw [update_self]
  by_cases hx : f x < 0
  · rw [tagged,ite_eq_left hx]
    simpa only [T,width,intBits,decide_eq_true hx,select] using
      hc.seq (hu'.seq (emit_runs _ hk _ hf (g x)))
  · rw [tagged,ite_eq_right hx,update_eq_self]
    have hr := hc.mono (by unfold T width; omega : 2*(intBits (f x)).length+1 ≤ T)
    simpa only [intBits,decide_eq_false hx,select] using hr

namespace Reduce
open Thin

def fresh (z score : ℤ) : List ℤ → ℤ
  | [] => score
  | j::js => if -(z-j)^2 < 0 then fresh z score js else 0

theorem fresh_neg (z score : ℤ) (js : List ℤ) :
    fresh z score js < 0 ↔ z ∉ js ∧ score < 0 := by
  induction js with
  | nil => simp [fresh]
  | cons j js ih =>
    by_cases h : z = j
    · simp [fresh,h]
    · have ht := neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
      rw [fresh,ite_eq_left ht,ih]
      simp [h]

def freshExpr (p : Expr G f) (q : Expr G g) :
    (ts : List (Term G)) → Expr G (fun x => fresh (f x) (g x) (ts.map fun t => t.val x))
  | [] => q
  | t::ts => ((p.sub t.program).pow 2).neg.negCase (freshExpr p q ts) (Expr.const G 0)

theorem filter_step (n : ℕ) (a : Coeff) (j : ℤ) (js : List ℤ) :
    tagged (fresh j (changeAt n a j) js) j (Code.listBits signedCode (filterCells n a js)) =
      Code.listBits signedCode (filterCells n a (j::js)) := by
  by_cases hj : j ∈ js
  · simp [tagged,fresh_neg,filterCells,List.dedup_cons_of_mem hj,hj]
  · by_cases hc : changeAt n a j < 0
    · simp [tagged,fresh_neg,filterCells,List.dedup_cons_of_notMem hj,hj,hc,
        Code.listBits,signedCode]
    · simp [tagged,fresh_neg,filterCells,List.dedup_cons_of_notMem hj,hj,hc]

variable {a : α → Coeff}

def signExpr (n : ℕ) {a : α → Coeff} (p : Vector G n a) (z : Expr G f) :
    Expr G (fun x => signZ n (a x) (f x)) :=
  match n with
  | 0 => Expr.const G 0
  | n+1 =>
    let e := p.evaluate z
    e.negCase (Expr.const G (-1))
      (e.neg.negCase (Expr.const G 1) (signExpr n p.derivative z))

def rankExpr (n : ℕ) {a : α → Coeff} (p : Vector G n a) (z : Expr G f) :
    Expr G (fun x => rankZ n (a x) (f x)) :=
  match n with
  | 0 => Expr.const G 0
  | n+1 =>
    let q := p.derivative
    (rankExpr n q z).add (((p.evaluate z).mul (signExpr n q z)).negCase
      (Expr.const G 1) (Expr.const G 0))

def changeExpr {n : ℕ} (p : Vector G n a) (z : Expr G f) :
    Expr G (fun x => changeAt n (a x) (f x)) :=
  (rankExpr n p (z.add (Expr.const G 1))).sub (rankExpr n p z)

variable {n : ℕ}

def selectWrite (p : Vector G n a) : List (Term G) → Cmd
  | [] => push 0 false
  | t::ts =>
    selectWrite p ts ;;
      maybe (freshExpr t.program (changeExpr p t.program) ts) t.program

theorem selectWrite_runs (p : Vector G n a) (hk : 0 < G.base)
    (hout : ∀ x σ w, G.valid x σ → G.valid x (update σ 0 w)) (ts : List (Term G)) :
    ∃ B : Budget, ∀ x σ, G.valid x σ → Free G.base σ → σ 0 = [] →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (G.L x) ∧
        Runs (selectWrite p ts) σ t (update σ 0 (Code.listBits signedCode
          (filterCells n (a x) (ts.map fun t => t.val x)))) := by
  induction ts with
  | nil =>
    refine ⟨Budget.unit,fun x σ _ _ h => ⟨1,?_,?_⟩⟩
    · rw [Budget.soft_unit]; exact_mod_cast G.positive x
    · exact Runs.push.congr (by simp [h,filterCells,Code.listBits])
  | cons y ys ih =>
    obtain ⟨P,hp⟩ := ih
    obtain ⟨Q,hq⟩ := maybe_runs (freshExpr y.program (changeExpr p y.program) ys) y.program hk
    refine ⟨P.join Q,fun x σ hv hf h₀ => ?_⟩
    obtain ⟨t,ht,ht'⟩ := hp x σ hv hf h₀
    let tail := Code.listBits signedCode (filterCells n (a x) (ys.map fun z => z.val x))
    have hf' : Free G.base (update σ 0 tail) := by
      intro i hi
      rw [update_of_ne (by omega : i ≠ 0),hf i hi]
    obtain ⟨u,hu,hu'⟩ := hq x _ (hout x σ tail hv) hf'
    rw [update_self,update_idem] at hu'
    unfold tail at hu'
    rw [filter_step] at hu'
    exact ⟨_,by rw [Nat.cast_add]; exact (add_le_add ht hu).trans (P.soft_add_le Q _),ht'.seq hu'⟩

def onCache (p : Vector G n a) (ts : List (Term G)) : Vector (cached G ts) n a :=
  ⟨fun i hi => (p.get i hi).cachedLift ts⟩

def process (p : Vector G n a) (ts : List (Term G)) : Cmd :=
  assign G.base ts ;; selectWrite (onCache p ts) (fromCache ts).items ;; discard G.base ts.length

theorem process_runs (p : Vector G n a) (hk : 0 < G.base)
    (hout : ∀ x σ w, G.valid x σ → G.valid x (update σ 0 w)) (ts : List (Term G)) :
    ∃ B : Budget, ∀ x σ, G.valid x σ → Free G.base σ → σ 0 = [] →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (G.L x) ∧
        Runs (process p ts) σ t (update σ 0 (Code.listBits signedCode
          (filterCells n (a x) (ts.map fun t => t.val x)))) := by
  obtain ⟨P,hp⟩ := cache_runs G.base le_rfl ts
  have hh : ∀ x σ w, (cached G ts).valid x σ → (cached G ts).valid x (update σ 0 w) := by
    intro x σ w h
    refine ⟨hout _ _ _ h.1,?_⟩
    intro i hi
    exact (update_of_ne (by omega : G.base+i ≠ 0) _ _).trans (h.2 i hi)
  obtain ⟨Q,hq⟩ := selectWrite_runs (onCache p ts) (by simp [cached]; omega) hh
    (fromCache ts).items
  refine ⟨(P.join Q).join P,fun x σ hv hf h₀ => ?_⟩
  let js := ts.map fun t => t.val x
  let u := fill G.base σ js
  let w := Code.listBits signedCode (filterCells n (a x) js)
  have hu : (cached G ts).valid x u := by
    refine ⟨G.frame hv (fill_low G.base σ js),?_⟩
    intro i hi
    unfold u
    rw [fill_slot _ _ js i (by simpa [js] using hi)]
    simp [js]
  have hf' : Free (cached G ts).base u := by
    simpa only [cached,js,List.length_map] using fill_free _ σ js hf
  have hf'' : Free G.base (update σ 0 w) := by
    intro i hi
    rw [update_of_ne (by omega : i ≠ 0),hf i hi]
  obtain ⟨t,_,ht,ht',_⟩ := hp x σ hv hf
  obtain ⟨v,hv₁,hv₂⟩ := hq x u hu hf' ((fill_low _ _ _ 0 hk).trans h₀)
  obtain ⟨_,r,hr,_,hr'⟩ := hp x _ (hout x σ w hv) hf''
  rw [(fromCache ts).values,fill_zero _ _ _ hk] at hv₂
  refine ⟨_,?_,ht'.seq (hv₂.seq hr')⟩
  have ht₁ : (t:ℝ) ≤ P.soft (G.L x) := by push_cast at ht; linarith
  have hr₁ : (r:ℝ) ≤ P.soft (G.L x) := by push_cast at hr; linarith
  rw [Nat.cast_add,Nat.cast_add,← add_assoc]
  exact (add_le_add ((add_le_add ht₁ hv₁).trans (P.soft_add_le Q _)) hr₁).trans
    ((P.join Q).soft_add_le P _)

def gridExpr {d : ℕ} (p : Vector G (d+1) a) :
    Batch G (fun x => Thin.grid d (a x)) :=
  p.outputExpr.flat (fun _ j => [j-1,j]) fun t =>
    Batch.cons (t.program.sub (Expr.const G 1)) (Batch.cons t.program (Batch.nil _))

end Reduce
end Fast.Machine

namespace Fast.Thin
open EntropyFiber.Roots.Fast.Machine Cmd Function

/-- The degree-bounded output version. Its input layout agrees with
Fast.Machine.program, and only register 0 is changed on return. -/
def programWith (d : ℕ) (M : Division.FastMultiply) (F : FloorImpl) :=
  Reduce.process (inputs d M F) (Reduce.gridExpr (inputs d M F)).items

theorem programWith_runs (d : ℕ) (M : Division.FastMultiply) (F : FloorImpl) :
    ∃ B : Budget, ∀ p : List ℤ, realPoly p ≠ 0 →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (tau p) ∧
        Runs (programWith d M F) (input d p) t
          (update (input d p) 0 ((Code.list signedCode).enc (indices d p))) := by
  let vs := Reduce.gridExpr (inputs d M F)
  have hout : ∀ p σ w, (context d M F).valid p σ → (context d M F).valid p (update σ 0 w) := by
    intro p σ w hv i hi
    rw [update_of_ne (by omega : i+1 ≠ 0),hv i hi]
  obtain ⟨B,hB⟩ := Reduce.process_runs (inputs d M F) (by simp [context]) hout vs.items
  refine ⟨B,fun p hp => ?_⟩
  have hv : (context d M F).valid p (input d p) := by
    intro i hi
    simp [input,hi]
  have hf : Free (context d M F).base (input d p) := by
    intro r hr
    change d+2 ≤ r at hr
    cases r with
    | zero => rfl
    | succ r => simp [input,show ¬ r < d+1 by omega]
  obtain ⟨t,ht,hr⟩ := hB p _ hv hf rfl
  rw [vs.values] at hr
  exact ⟨t,by simpa [context,max_eq_right (positive_tau p hp)] using ht,hr⟩

def program (d : ℕ) := programWith d Division.fastMultiply (Bridge.floor Division.fastMultiply)

theorem program_runs (d : ℕ) :
    ∃ B : Budget, ∀ p : List ℤ, realPoly p ≠ 0 →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (tau p) ∧
        Runs (program d) (input d p) t
          (update (input d p) 0 ((Code.list signedCode).enc (indices d p))) :=
  programWith_runs d Division.fastMultiply (Bridge.floor Division.fastMultiply)

theorem program_affordable (d : ℕ) :
    Cmd.Affordable (program d)
      (fun p : {p : List ℤ // realPoly p ≠ 0} => tau p.val) (fun _ => 1)
      (fun p => input d p.val)
      (fun p => update (input d p.val) 0 ((Code.list signedCode).enc (indices d p.val))) := by
  obtain ⟨B,hB⟩ := program_runs d
  refine ⟨0,B,fun p => ?_⟩
  obtain ⟨t,ht,hr⟩ := hB p.val p.property
  refine ⟨t,?_,hr⟩
  rw [pow_zero,one_mul]
  exact ht.trans (B.soft_mono (Nat.le_add_right _ _))

/-- Sections 9.10–9.11. The list consists of distinct integer left
endpoints and has size at most the actual degree, even with high zero
padding. The cost includes generation, duplicate tests, and serialization. -/
theorem full_spec (d : ℕ) :
    ∃ (c : Cmd) (B : Budget), ∀ p : List ℤ, realPoly p ≠ 0 →
      (realPoly p).natDegree ≤ d →
      ∃ (t : ℕ) (js : List ℤ), (t:ℝ) ≤ B.soft (tau p) ∧
        (c.toRun (input d p) (Code.list signedCode)).leaf [] = some ⟨js,t,0⟩ ∧
        js.Nodup ∧ js.length ≤ (realPoly p).natDegree ∧
        ((Code.list signedCode).enc js).length ≤ (realPoly p).natDegree * (2*tau p+8) + 1 ∧
        (∀ j ∈ js, (intBits j).length ≤ tau p + 3) ∧
        (∀ I ∈ js.map cell, I.hi - I.lo = 1) ∧
        ∀ x : ℝ, (realPoly p).eval x = 0 →
          ∃ I ∈ js.map cell, I.Contains x := by
  obtain ⟨B,hB⟩ := program_runs d
  refine ⟨program d,B,fun p hp hd => ?_⟩
  obtain ⟨T,hT,hr⟩ := hB p hp
  obtain ⟨t,ht,hleaf⟩ := hr.leaf (E := Code.list signedCode) (x := indices d p) (update_self ..)
  obtain ⟨hn,hl,hs,hw,_⟩ := spec d p hp hd
  exact ⟨t,indices d p,(Nat.cast_le.mpr ht).trans hT,hleaf,hn,hl,hs,bits d p hp,hw,
    cover_spec d p hp hd⟩

end Fast.Thin

/-! ## Calling the cover on the output stacks of an eliminant program

The polynomial is dense through the fixed upper degree d. The caller may
use arbitrary source registers. A copied block and the root computation
are placed above the caller, then only the self-delimiting list remains.
No assumption on squarefreeness or the real roots is involved. -/
namespace Fast.Port
open EntropyFiber.Roots.Fast.Machine Cmd Function

def coefficients (d : ℕ) (Q : Polynomial ℤ) : List ℤ :=
  (List.range (d+1)).map Q.coeff

theorem coeff_at (d : ℕ) (Q : Polynomial ℤ) (i : ℕ) (hi : i < d+1) :
    coeffs (coefficients d Q) i = Q.coeff i := by
  simp [coeffs,coefficients,hi]

theorem coefficients_real (d : ℕ) (Q : Polynomial ℤ) (hd : Q.natDegree ≤ d) :
    realPoly (coefficients d Q) = Q.map (algebraMap ℤ ℝ) := by
  ext i
  rw [real_coeff,coeff_map]
  by_cases hi : i < d+1
  · change ((coeffs (coefficients d Q) i:ℤ):ℝ) = _
    rw [coeff_at _ _ i hi]
    simp
  · have hh := coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)
    rw [hh,map_zero,List.getElem?_eq_none (by simp [coefficients]; omega)]
    simp

theorem coefficients_spec (d : ℕ) (Q : Polynomial ℤ) (hq : Q ≠ 0) (hd : Q.natDegree ≤ d) :
    realPoly (coefficients d Q) ≠ 0 ∧
    (realPoly (coefficients d Q)).natDegree = Q.natDegree := by
  have hin : Injective (algebraMap ℤ ℝ) := by
    intro x y h
    simpa using h
  rw [coefficients_real _ _ hd]
  exact ⟨fun h => hq (Polynomial.map_injective _ hin (h.trans (Polynomial.map_zero _).symm)),
    natDegree_map_eq_of_injective hin _⟩

theorem coefficients_tau (d : ℕ) (Q : Polynomial ℤ) (m : ℕ)
    (h : ∀ i : Fin (d+1), (intBits (Q.coeff i.val)).length ≤ m) :
    tau (coefficients d Q) ≤ m := by
  have aux (p : List ℤ) (hp : ∀ z ∈ p, (intBits z).length ≤ m) : tau p ≤ m := by
    induction p with
    | nil => exact Nat.zero_le _
    | cons z p ih =>
      rw [tau]
      have hx := hp z (by simp)
      rw [length_intBits] at hx
      exact max_le (by omega) (ih fun i hi => hp i (List.mem_cons_of_mem _ hi))
  apply aux
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact h ⟨i,List.mem_range.mp hi⟩

def packed (d : ℕ) (p : List ℤ) := List.ofFn fun i : Fin (d+1) => coeffs p i.val

theorem graft_input (d k : ℕ) (p : List ℤ) (σ : Store) (hf : Free k σ) :
    graft (fun i => k+i) (input d p) σ = fill (k+1) σ (packed d p) := by
  funext r
  rw [Division.graft_block]
  by_cases h : r < k
  · rw [ite_eq_left h,fill_low _ _ _ _ (by omega)]
  rw [ite_eq_right h]
  by_cases hz : r = k
  · subst r
    rw [Nat.sub_self,fill_low _ _ _ _ (by omega),hf k le_rfl]
    rfl
  let j := r-(k+1)
  have hj : r = k+1+j := by unfold j; omega
  have hh : r-k = j+1 := by omega
  rw [hh,input]
  have hlen : (packed d p).length = d+1 := List.length_ofFn
  split
  · next hl =>
    rw [hj,fill_slot _ _ _ _ (by omega)]
    simp only [packed,List.getElem_ofFn]
  · exact (fill_free (k+1) σ (packed d p) (hf.mono (by omega)) _ (by omega)).symm

theorem fill_update (k : ℕ) (σ : Store) (l : List ℤ) (i : ℕ) (hi : i < k) (w : List Bool) :
    update (fill k σ l) i w = fill k (update σ i w) l := by
  induction l generalizing k σ with
  | nil => rfl
  | cons z zs ih => rw [fill,fill,ih _ _ (by omega),update_comm hi.ne']

def caller (d k : ℕ) (out : Fin (d+1) → ℕ) : Context (List ℤ) where
  product := Division.fastMultiply
  divide := Bridge.floor Division.fastMultiply
  L := (context d).L
  positive := (context d).positive
  base := k
  valid p σ := ∀ i, out i < k ∧ σ (out i) = intBits (coeffs p i.val)
  frame := by
    intro p σ τ h hv i
    exact ⟨(h i).1,(hv _ (h i).1).trans (h i).2⟩

def pulls (d k : ℕ) (out : Fin (d+1) → ℕ) (ho : ∀ i, out i < k) :
    Batch (caller d k out) (packed d) where
  items := List.ofFn fun i : Fin (d+1) =>
    ⟨fun p => coeffs p i.val,Expr.read _ _ (out i) (ho i) (fun _ _ h => (h i).2)
      ((inputs d).get i.val i.isLt).size⟩
  values p := by
    rw [List.map_ofFn]
    rfl

def call (d k : ℕ) (out : Fin (d+1) → ℕ) (ho : ∀ i, out i < k) : Cmd :=
  let ts := (pulls d k out ho).items
  assign (k+1) ts ;; (Thin.program d).rename (fun i => k+i) ;; discard (k+1) ts.length

theorem call_runs (d k : ℕ) (out : Fin (d+1) → ℕ) (ho : ∀ i, out i < k) :
    ∃ B : Budget, ∀ p : List ℤ, realPoly p ≠ 0 → ∀ σ : Store,
      (∀ i, σ (out i) = intBits (coeffs p i.val)) → Free k σ →
      ∃ t : ℕ, (t:ℝ) ≤ B.soft (tau p) ∧
        Runs (call d k out ho) σ t (update σ k ((Code.list signedCode).enc (Thin.indices d p))) := by
  let ts := pulls d k out ho
  obtain ⟨P,hP⟩ := cache_runs (k+1) (by simp [caller]) ts.items
  obtain ⟨D,hD⟩ := Thin.program_runs d
  refine ⟨P.join (D.join P),fun p hp σ hs hf => ?_⟩
  let w := (Code.list signedCode).enc (Thin.indices d p)
  have hv : (caller d k out).valid p σ := fun i => ⟨ho i,hs i⟩
  have hv' : (caller d k out).valid p (update σ k w) := Context.put hv le_rfl _
  obtain ⟨t,_,ht,ht',_⟩ := hP p σ hv (hf.mono (by omega))
  obtain ⟨_,v,hv₁,_,hv₂⟩ := hP p _ hv' (hf.put le_rfl _)
  obtain ⟨u,hu,hu'⟩ := hD p hp
  have hin : Injective (fun i => k+i) := fun _ _ => Nat.add_left_cancel
  have hr := hu'.rename hin σ
  rw [graft_update hin,graft_input _ _ _ _ hf,fill_update _ _ _ _ (by omega)] at hr
  rw [ts.values] at ht' hv₂
  refine ⟨_,?_,ht'.seq (hr.seq hv₂)⟩
  have he : (caller d k out).L p = tau p := max_eq_right (positive_tau p hp)
  rw [he,Nat.cast_add] at ht hv₁
  rw [Nat.cast_add,Nat.cast_add]
  have h₁ : (t:ℝ) ≤ P.soft (tau p) := by linarith
  have h₂ : (v:ℝ) ≤ P.soft (tau p) := by linarith
  exact (add_le_add h₁ ((add_le_add hu h₂).trans (D.soft_add_le P _))).trans
    (P.soft_add_le _ _)

def roots (d : ℕ) (Q : Polynomial ℤ) := Thin.indices d (coefficients d Q)

theorem roots_spec (d : ℕ) (Q : Polynomial ℤ) (hq : Q ≠ 0) (hd : Q.natDegree ≤ d) :
    (roots d Q).Nodup ∧ (roots d Q).length ≤ Q.natDegree ∧
    (∀ j ∈ roots d Q, (intBits j).length ≤ tau (coefficients d Q) + 3) ∧
    ∀ x : ℝ, aeval x Q = 0 → ∃ j ∈ roots d Q, (j:ℝ) ≤ x ∧ x ≤ j+1 := by
  obtain ⟨hp,he⟩ := coefficients_spec d Q hq hd
  obtain ⟨hn,hl,_,_,hh⟩ := Thin.spec d _ hp (he.le.trans hd)
  refine ⟨hn,hl.trans he.le,Thin.bits d _ hp,fun x hx => ?_⟩
  rw [aeval_def,← eval_map,← coefficients_real d Q hd] at hx
  obtain ⟨j,hj,h₁,h₂⟩ := hh x hx
  exact ⟨j,hj,h₁.le,h₂⟩

theorem rescale (H : ℕ) (D : Budget) :
    ∃ B : Budget, ∀ L : ℕ, 1 ≤ L → D.soft (H*L) ≤ B.soft L := by
  let L : {n : ℕ // 1 ≤ n} → ℕ := Subtype.val
  have hm : PolySoft L (fun _ => 1) (fun x => ((H * L x : ℕ) : ℝ)) := by
    refine ⟨0,Budget.unit.scale (H+1) (by positivity),fun x => ?_⟩
    rw [Budget.soft_scale,Budget.soft_unit,pow_zero,one_mul]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) H,Nat.cast_nonneg (α := ℝ) (L x)]
  obtain ⟨B,hB⟩ := (PolySoft.soft_comp (fun _ => le_rfl) hm D).to_soft (fun x => x.property)
  exact ⟨B,fun n hn => hB ⟨n,hn⟩⟩

/-- The caller may place its coefficients in arbitrary registers below k.
The time bound depends on the original length L, not on the contents of
the caller's other registers. -/
theorem call_soft (d k H : ℕ) (out : Fin (d+1) → ℕ) (ho : ∀ i, out i < k) :
    ∃ B : Budget, ∀ (Q : Polynomial ℤ) (L : ℕ) (σ : Store),
      Q ≠ 0 → Q.natDegree ≤ d →
      (∀ i, σ (out i) = intBits (Q.coeff i.val) ∧ (intBits (Q.coeff i.val)).length ≤ H*L) →
      Free k σ → ∃ t : ℕ, (t:ℝ) ≤ B.soft L ∧
        Runs (call d k out ho) σ t (update σ k ((Code.list signedCode).enc (roots d Q))) := by
  obtain ⟨P,hP⟩ := call_runs d k out ho
  obtain ⟨B,hB⟩ := rescale H P
  refine ⟨B,fun Q L σ hq hd hs hf => ?_⟩
  have hp := (coefficients_spec d Q hq hd).1
  have ht := coefficients_tau d Q (H*L) fun i => (hs i).2
  have hL : 1 ≤ L := by
    have hpos := (positive_tau _ hp).trans ht
    by_contra! h
    rw [show L = 0 by omega,mul_zero] at hpos
    omega
  obtain ⟨t,h₁,h₂⟩ := hP _ hp σ (fun i => by
    rw [coeff_at d Q _ i.isLt]; exact (hs i).1) hf
  exact ⟨t,h₁.trans ((P.soft_mono ht).trans (hB L hL)),h₂⟩

/-- For the interface of ticket 16, a free return register and a composite
program are fixed before the right-hand side and its polynomial. -/
theorem compose (s d H : ℕ) (c : Cmd) (out : Fin (d+1) → ℕ) (D : Budget) :
    ∃ (p : Cmd) (k : ℕ) (B : Budget), (∀ i, out i < k) ∧
      ∀ (b : RHS s) (Q : Polynomial ℤ) (T : ℕ) (σ : Store),
        Q ≠ 0 → Q.natDegree ≤ d →
        (T:ℝ) ≤ D.soft (inputLength b) → Runs c (load b) T σ →
        (∀ i, σ (out i) = intBits (Q.coeff i.val) ∧
          (intBits (Q.coeff i.val)).length ≤ H*inputLength b) →
        ∃ t : ℕ, (t:ℝ) ≤ B.soft (inputLength b) ∧
          Runs p (load b) t (update σ k ((Code.list signedCode).enc (roots d Q))) := by
  let k := s + Division.lastWrite c + Finset.univ.sup out + 1
  have ho : ∀ i, out i < k := by
    intro i
    have h : out i ≤ Finset.univ.sup out := Finset.le_sup (Finset.mem_univ i)
    unfold k
    omega
  obtain ⟨B,hB⟩ := call_soft d k H out ho
  refine ⟨c ;; call d k out ho,k,D.join B,ho,fun b Q T σ hq hd ht hr hs => ?_⟩
  have hf : Free k σ := by
    obtain ⟨_,_,he⟩ := hr
    intro i hi
    unfold k at hi
    rw [Division.outside he (by omega : Division.lastWrite c < i),load_beyond b (by omega)]
  obtain ⟨u,hu,hu'⟩ := hB Q _ σ hq hd hs hf
  refine ⟨_,?_,hr.seq hu'⟩
  rw [Nat.cast_add]
  exact (add_le_add ht hu).trans (D.soft_add_le B _)

end Fast.Port

end EntropyFiber.Roots
