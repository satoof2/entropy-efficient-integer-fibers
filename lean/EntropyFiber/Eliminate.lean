module

public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.GetD
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
public import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination

/-!
# Elimination after specialization (main.pdf, Sections 9.6–9.8)

The input is a list of polynomials over a field, obtained by substituting the right-hand side.
`step` is the procedure of Section 9.7: pairs are queued oldest first, S-polynomials are divided
by the current list taking the first applicable divisor, and nonzero remainders are appended
after normalization. `anext` keeps only supports and allows every cancellation pattern.

* `exists_uniform_bound` (Lemma 9.4): for fixed number of generators and a fixed finite set of
  possible monomials, one bound on the number of steps and one finite set of monomials serve
  every field and every coefficient vector, including vanishing leading coefficients.
* `isGroebnerBasis_final`: the output is a Gröbner basis of the generated ideal, by the
  S-polynomial criterion of TauCeti.
* `eliminant_ne_zero`, `aeval_eliminant`: for the lexicographic order with the retained variable
  last, the output contains a nonzero univariate polynomial vanishing at every common zero,
  provided the ideal contains one (Section 9.6). `eliminantAt` and `exists_uniform_eliminantAt`
  treat every coordinate of `Fin (n + 1)` with one bound on steps and degree.
* `coeffIn_iterate`, `coeff_eliminant_mem`: after `k` steps every coefficient is obtained from the
  input coefficients by at most `3k + 1` rounds of field operations (input to Section 9.9).

The existence of a nonzero univariate polynomial in the ideal (Lemma 9.3) is a hypothesis here.
-/

@[expose] public section

namespace EntropyFiber.Eliminate

open MvPolynomial MonomialOrder

noncomputable section

open Classical

/-! ## Finitely branching well-founded systems -/

section Tree

variable {α : Type*} {next : α → Finset α}

/-- The longest number of steps from `a`. -/
def height (hwf : WellFounded fun b a => b ∈ next a) : α → ℕ :=
  hwf.fix fun a ih => (next a).attach.sup fun b => ih b.1 b.2 + 1

theorem height_eq (hwf : WellFounded fun b a => b ∈ next a) (a : α) :
    height hwf a = (next a).attach.sup fun b => height hwf b.1 + 1 :=
  hwf.fix_eq _ a

theorem height_lt (hwf : WellFounded fun b a => b ∈ next a) {a b : α} (h : b ∈ next a) :
    height hwf b < height hwf a := by
  rw [height_eq hwf a]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun b : {x // x ∈ next a} => height hwf b.1 + 1)
      (Finset.mem_attach _ ⟨b, h⟩))

/-- The finite set of states reachable from `a`. -/
def reach (hwf : WellFounded fun b a => b ∈ next a) : α → Finset α :=
  hwf.fix fun a ih => insert a ((next a).attach.biUnion fun b => ih b.1 b.2)

theorem reach_eq (hwf : WellFounded fun b a => b ∈ next a) (a : α) :
    reach hwf a = insert a ((next a).attach.biUnion fun b => reach hwf b.1) :=
  hwf.fix_eq _ a

theorem mem_reach_self (hwf : WellFounded fun b a => b ∈ next a) (a : α) : a ∈ reach hwf a := by
  rw [reach_eq]; exact Finset.mem_insert_self _ _

theorem reach_subset (hwf : WellFounded fun b a => b ∈ next a) {a b : α} (h : b ∈ next a) :
    reach hwf b ⊆ reach hwf a := by
  intro c hc
  rw [reach_eq hwf a]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨⟨b, h⟩, Finset.mem_attach _ _, hc⟩)

end Tree

/-! ## States of the procedure -/

/-- Control position: waiting for the next pair, or dividing the S-polynomial of `(i, j)` with
working dividend `p` and remainder `r`. -/
inductive Phase (P : Type*) where
  | idle
  | div (i j : ℕ) (p r : P)

/-- Ordered basis list, queue of index pairs, and control position. -/
structure State (P : Type*) where
  basis : List P
  queue : List (ℕ × ℕ)
  phase : Phase P

def Phase.map {P Q : Type*} (f : P → Q) : Phase P → Phase Q
  | .idle => .idle
  | .div i j p r => .div i j (f p) (f r)

def State.map {P Q : Type*} (f : P → Q) (s : State P) : State Q :=
  ⟨s.basis.map f, s.queue, s.phase.map f⟩

/-- New pairs of the entry with index `n`, older entries first. -/
def pairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (i, n)

/-- Pairs of an initial list of length `n`. -/
def initQueue : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => initQueue n ++ pairs n

theorem mem_pairs {n : ℕ} {ij : ℕ × ℕ} : ij ∈ pairs n ↔ ij.1 < n ∧ ij.2 = n := by
  obtain ⟨i, j⟩ := ij
  simp only [pairs, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

theorem mem_initQueue {n : ℕ} {ij : ℕ × ℕ} : ij ∈ initQueue n ↔ ij.1 < ij.2 ∧ ij.2 < n := by
  induction n with
  | zero => simp [initQueue]
  | succ n ih =>
    rw [initQueue, List.mem_append, ih, mem_pairs]
    omega

variable {σ : Type*} (m : MonomialOrder σ)

/-! ## The concrete procedure of Section 9.7 -/

section Concrete

variable {K : Type*} [Field K]

/-- Divide by the leading coefficient. -/
def normalize (p : MvPolynomial σ K) : MvPolynomial σ K := C (m.leadingCoeff p)⁻¹ * p

/-- Cancel the leading term of `p` by a monomial multiple of `g`. -/
def reduceBy (p g : MvPolynomial σ K) : MvPolynomial σ K :=
  p - monomial (m.degree p - m.degree g) (m.leadingCoeff p / m.leadingCoeff g) * g

/-- Delete zero generators, normalize the others, keep their order and queue all pairs. -/
def initial (gens : List (MvPolynomial σ K)) : State (MvPolynomial σ K) :=
  let B := (gens.filter fun g => g ≠ 0).map (normalize m)
  ⟨B, initQueue B.length, .idle⟩

/-- One step of Section 9.7. `none` means the queue is empty. -/
def step (s : State (MvPolynomial σ K)) : Option (State (MvPolynomial σ K)) :=
  match s.phase with
  | .idle =>
    match s.queue with
    | [] => none
    | (i, j) :: q => some ⟨s.basis, q, .div i j (m.sPolynomial (s.basis.getD i 0)
        (s.basis.getD j 0)) 0⟩
  | .div i j p r =>
    if p = 0 then
      if r = 0 then some ⟨s.basis, s.queue, .idle⟩
      else some ⟨s.basis ++ [normalize m r], s.queue ++ pairs s.basis.length, .idle⟩
    else
      match s.basis.find? fun g => decide (m.degree g ≤ m.degree p) with
      | some g => some ⟨s.basis, s.queue, .div i j (reduceBy m p g) r⟩
      | none => some ⟨s.basis, s.queue, .div i j (p - m.leadingTerm p) (r + m.leadingTerm p)⟩

/-- Advance by one step, staying at a terminal state. -/
def advance (s : State (MvPolynomial σ K)) : State (MvPolynomial σ K) := (step m s).getD s

end Concrete

/-! ## The abstract procedure on supports -/

section Abstract

/-- The leading monomial of a support. -/
def adeg (s : Finset (σ →₀ ℕ)) : σ →₀ ℕ := m.toSyn.symm (s.sup m.toSyn)

theorem degree_eq_adeg {R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    m.degree p = adeg m p.support := rfl

/-- Possible support of an S-polynomial. -/
def sCand (a b : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) :=
  a.image (· + (adeg m b - adeg m a)) ∪ b.image (· + (adeg m a - adeg m b))

/-- Possible support after cancelling the leading term of `p` by `g`. -/
def rCand (p g : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) :=
  (p ∪ g.image (· + (adeg m p - adeg m g))).filter fun x => m.toSyn x < m.toSyn (adeg m p)

/-- All abstract successors. Coefficients are forgotten and every cancellation is allowed. -/
def anext (s : State (Finset (σ →₀ ℕ))) : Finset (State (Finset (σ →₀ ℕ))) :=
  match s.phase with
  | .idle =>
    match s.queue with
    | [] => ∅
    | (i, j) :: q => (sCand m (s.basis.getD i ∅) (s.basis.getD j ∅)).powerset.image
        fun P => ⟨s.basis, q, .div i j P ∅⟩
  | .div i j p r =>
    if p = ∅ then
      if r = ∅ then {⟨s.basis, s.queue, .idle⟩}
      else if ∀ g ∈ s.basis, ¬ adeg m g ≤ adeg m r then
        {⟨s.basis ++ [r], s.queue ++ pairs s.basis.length, .idle⟩}
      else ∅
    else
      match s.basis.find? fun g => decide (adeg m g ≤ adeg m p) with
      | some g => (rCand m p g).powerset.image fun P => ⟨s.basis, s.queue, .div i j P r⟩
      | none => (insert (adeg m p) r).powerset.image
          fun R => ⟨s.basis, s.queue, .div i j (p.erase (adeg m p)) R⟩

/-- Abstract initial state: delete empty supports and queue all pairs. -/
def absInit (l : List (Finset (σ →₀ ℕ))) : State (Finset (σ →₀ ℕ)) :=
  let B := l.filter fun s => s ≠ ∅
  ⟨B, initQueue B.length, .idle⟩

/-- The monomial ideal of the leading monomials of an abstract basis. -/
def leadIdeal (B : List (Finset (σ →₀ ℕ))) : Ideal (MvPolynomial σ ℚ) :=
  Ideal.span ((fun d => monomial d (1 : ℚ)) '' (adeg m '' {s | s ∈ B}))

/-- Largest monomial of a support, `⊥` for the empty support. -/
def dsup (p : Finset (σ →₀ ℕ)) : WithBot m.syn := p.sup fun x => (m.toSyn x : WithBot m.syn)

/-- Termination measure: leading ideal (increasing), unfinished pairs, dividend. -/
def rank (s : State (Finset (σ →₀ ℕ))) :
    Ideal (MvPolynomial σ ℚ) × ℕ × WithTop (WithBot m.syn) :=
  match s.phase with
  | .idle => (leadIdeal m s.basis, s.queue.length, ⊤)
  | .div _ _ p _ => (leadIdeal m s.basis, s.queue.length + 1, WithTop.some (dsup m p))

theorem dsup_eq {p : Finset (σ →₀ ℕ)} (hp : p ≠ ∅) :
    dsup m p = (m.toSyn (adeg m p) : WithBot m.syn) := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hp
  simp only [dsup, adeg, AddEquiv.apply_symm_apply]
  rw [Finset.coe_sup_of_nonempty ⟨a, ha⟩]
  rfl

theorem toSyn_le_adeg {p : Finset (σ →₀ ℕ)} {x : σ →₀ ℕ} (hx : x ∈ p) :
    m.toSyn x ≤ m.toSyn (adeg m p) := by
  simp only [adeg, AddEquiv.apply_symm_apply]
  exact Finset.le_sup (f := m.toSyn) hx

theorem adeg_mem {p : Finset (σ →₀ ℕ)} (hp : p ≠ ∅) : adeg m p ∈ p := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image p m.toSyn (Finset.nonempty_iff_ne_empty.2 hp)
  have : adeg m p = x := by
    apply m.toSyn.injective
    exact le_antisymm (by simp only [adeg, AddEquiv.apply_symm_apply]; exact Finset.sup_le hmax)
      (toSyn_le_adeg m hx)
  exact this ▸ hx

theorem sup_lt_of_subset {p P : Finset (σ →₀ ℕ)} (hp : p ≠ ∅)
    (hP : ∀ x ∈ P, m.toSyn x < m.toSyn (adeg m p)) : dsup m P < dsup m p := by
  rw [dsup_eq m hp, dsup, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  exact fun x hx => WithBot.coe_lt_coe.2 (hP x hx)

theorem leadIdeal_lt {B : List (Finset (σ →₀ ℕ))} {r : Finset (σ →₀ ℕ)}
    (h : ∀ g ∈ B, ¬ adeg m g ≤ adeg m r) : leadIdeal m B < leadIdeal m (B ++ [r]) := by
  refine lt_of_le_of_ne (Ideal.span_mono ?_) fun heq => ?_
  · rintro _ ⟨d, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨adeg m s, ⟨s, List.mem_append_left _ hs, rfl⟩, rfl⟩
  · have hmem : monomial (adeg m r) (1 : ℚ) ∈ leadIdeal m (B ++ [r]) :=
      Ideal.subset_span ⟨adeg m r, ⟨r, by simp, rfl⟩, rfl⟩
    rw [← heq, leadIdeal, mem_ideal_span_monomial_image] at hmem
    obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := hmem (adeg m r) (by simp [support_monomial])
    exact h s hs hle

theorem anext_wf [Finite σ] : WellFounded fun t s => t ∈ anext m s := by
  have hwf : WellFounded (Prod.Lex (α := Ideal (MvPolynomial σ ℚ)) (· > ·)
      (Prod.Lex (α := ℕ) (β := WithTop (WithBot m.syn)) (· < ·) (· < ·))) :=
    WellFounded.prod_lex wellFounded_gt (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine Subrelation.wf (fun {t s} h => ?_) (InvImage.wf (rank m) hwf)
  obtain ⟨B, Q, φ⟩ := s
  cases φ with
  | idle =>
    cases Q with
    | nil => simp [anext] at h
    | cons ij q =>
      obtain ⟨i, j⟩ := ij
      simp only [anext, Finset.mem_image] at h
      obtain ⟨P, -, rfl⟩ := h
      simp only [InvImage, rank, List.length_cons]
      exact Prod.Lex.right _ (Prod.Lex.right _ (WithTop.coe_lt_top _))
  | div i j p r =>
    simp only [anext] at h
    split_ifs at h with hp hr hg
    · simp only [Finset.mem_singleton] at h
      subst h
      simp only [InvImage, rank]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))
    · simp only [Finset.mem_singleton] at h
      subst h
      simp only [InvImage, rank]
      exact Prod.Lex.left _ _ (leadIdeal_lt m hg)
    · simp at h
    · split at h
      · rename_i g hfind
        simp only [Finset.mem_image] at h
        obtain ⟨P, hP, rfl⟩ := h
        simp only [InvImage, rank]
        refine Prod.Lex.right _ (Prod.Lex.right _ (WithTop.coe_lt_coe.2 (sup_lt_of_subset m hp ?_)))
        intro x hx
        exact (Finset.mem_filter.1 (Finset.mem_powerset.1 hP hx)).2
      · simp only [Finset.mem_image] at h
        obtain ⟨R, -, rfl⟩ := h
        simp only [InvImage, rank]
        refine Prod.Lex.right _ (Prod.Lex.right _ (WithTop.coe_lt_coe.2 (sup_lt_of_subset m hp ?_)))
        intro x hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        exact lt_of_le_of_ne (toSyn_le_adeg m hx) (m.toSyn.injective.ne hne)

end Abstract

/-! ## Supports of the concrete operations -/

section Supports

variable {K : Type*} [Field K]

theorem support_monomial_mul_subset (e : σ →₀ ℕ) (c : K) (p : MvPolynomial σ K) :
    (monomial e c * p).support ⊆ p.support.image (· + e) := by
  intro x hx
  rw [mem_support_iff, coeff_monomial_mul'] at hx
  split_ifs at hx with he
  · refine Finset.mem_image.2 ⟨x - e, mem_support_iff.2 fun h => hx (by rw [h, mul_zero]), ?_⟩
    exact tsub_add_cancel_of_le he
  · exact absurd rfl hx

theorem support_sPolynomial_subset (a b : MvPolynomial σ K) :
    (m.sPolynomial a b).support ⊆ sCand m a.support b.support := by
  rw [sPolynomial]
  refine (support_sub _ _ _).trans (Finset.union_subset_union ?_ ?_)
  · exact support_monomial_mul_subset _ _ _
  · exact support_monomial_mul_subset _ _ _

theorem coeff_reduceBy_degree {p g : MvPolynomial σ K} (hg : g ≠ 0)
    (hgp : m.degree g ≤ m.degree p) : (reduceBy m p g).coeff (m.degree p) = 0 := by
  rw [reduceBy, coeff_sub, coeff_monomial_mul', ite_eq_left_iff.2 (fun h => absurd tsub_le_self h), tsub_tsub_cancel_of_le hgp]
  have : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hg
  rw [← leadingCoeff, ← leadingCoeff, div_mul_cancel₀ _ this, sub_self]

theorem support_reduceBy_subset {p g : MvPolynomial σ K} (hg : g ≠ 0)
    (hgp : m.degree g ≤ m.degree p) :
    (reduceBy m p g).support ⊆ rCand m p.support g.support := by
  intro x hx
  have hne : x ≠ m.degree p := by
    rintro rfl
    exact (mem_support_iff.1 hx) (coeff_reduceBy_degree m hg hgp)
  have hmem := (support_sub _ _ _) hx
  refine Finset.mem_filter.2 ⟨?_, ?_⟩
  · rcases Finset.mem_union.1 hmem with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (support_monomial_mul_subset _ _ _ h)
  · refine lt_of_le_of_ne ?_ (m.toSyn.injective.ne hne)
    rw [← degree_eq_adeg]
    rcases Finset.mem_union.1 hmem with h | h
    · exact m.le_degree h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (support_monomial_mul_subset _ _ _ h)
      calc m.toSyn (y + (m.degree p - m.degree g))
          = m.toSyn y + m.toSyn (m.degree p - m.degree g) := map_add _ _ _
        _ ≤ m.toSyn (m.degree g) + m.toSyn (m.degree p - m.degree g) := by
            gcongr; exact m.le_degree hy
        _ = m.toSyn (m.degree p) := by rw [← map_add, add_tsub_cancel_of_le hgp]

theorem support_sub_leadingTerm (p : MvPolynomial σ K) :
    (p - m.leadingTerm p).support = p.support.erase (m.degree p) := by
  ext x
  simp only [mem_support_iff, Finset.mem_erase, coeff_sub, leadingTerm, coeff_monomial,
    leadingCoeff]
  by_cases hx : x = m.degree p
  · subst hx; simp
  · simp [hx, Ne.symm hx]

theorem support_add_leadingTerm_subset (p r : MvPolynomial σ K) :
    (r + m.leadingTerm p).support ⊆ insert (m.degree p) r.support := by
  intro x hx
  rcases Finset.mem_union.1 (support_add hx) with h | h
  · exact Finset.mem_insert_of_mem h
  · rw [leadingTerm] at h
    exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 (support_monomial_subset h)))

theorem support_normalize {r : MvPolynomial σ K} (hr : r ≠ 0) :
    (normalize m r).support = r.support := by
  have hc : (m.leadingCoeff r)⁻¹ ≠ 0 := inv_ne_zero (m.leadingCoeff_ne_zero_iff.2 hr)
  ext x
  simp [normalize, mem_support_iff, coeff_C_mul, hc]

theorem normalize_ne_zero {r : MvPolynomial σ K} (hr : r ≠ 0) : normalize m r ≠ 0 := by
  intro h
  have := support_normalize m hr
  rw [h, support_zero] at this
  exact hr (support_eq_empty.1 this.symm)

theorem getD_support (B : List (MvPolynomial σ K)) (i : ℕ) :
    (B.map support).getD i ∅ = (B.getD i 0).support := by
  rw [← support_zero (R := K) (σ := σ), List.getD_map]

theorem initial_map (gens : List (MvPolynomial σ K)) :
    (initial m gens).map support = absInit (gens.map support) := by
  have hB : ((gens.filter fun g => g ≠ 0).map (normalize m)).map support =
      (gens.map support).filter fun s => s ≠ ∅ := by
    rw [List.filter_map, List.map_map]
    have hf : ((fun s : Finset (σ →₀ ℕ) => decide (s ≠ ∅)) ∘ support) =
        fun g : MvPolynomial σ K => decide (g ≠ 0) := by
      funext g; simp [support_eq_empty]
    rw [hf]
    refine List.map_congr_left fun g hg => ?_
    exact support_normalize m (by simpa using (List.mem_filter.1 hg).2)
  simp only [initial, absInit, State.map, Phase.map, ← hB, List.length_map]

end Supports

/-! ## Simulation and uniform bounds -/

section Simulation

variable {K : Type*} [Field K]

/-- Remainder terms are not divisible by leading monomials, and the basis has no zero. -/
def Light (s : State (MvPolynomial σ K)) : Prop :=
  (∀ g ∈ s.basis, g ≠ 0) ∧
  match s.phase with
  | .idle => True
  | .div _ _ _ r => ∀ x ∈ r.support, ∀ g ∈ s.basis, ¬ m.degree g ≤ x

theorem light_initial (gens : List (MvPolynomial σ K)) : Light m (initial m gens) := by
  refine ⟨fun g hg => ?_, trivial⟩
  simp only [initial] at hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact normalize_ne_zero m (by simpa using (List.mem_filter.1 hg').2)

theorem find?_degree_some {B : List (MvPolynomial σ K)} {p g : MvPolynomial σ K}
    (h : (B.find? fun g => decide (m.degree g ≤ m.degree p)) = some g) :
    g ∈ B ∧ m.degree g ≤ m.degree p :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem find?_degree_none {B : List (MvPolynomial σ K)} {p : MvPolynomial σ K}
    (h : (B.find? fun g => decide (m.degree g ≤ m.degree p)) = none) :
    ∀ g ∈ B, ¬ m.degree g ≤ m.degree p := by
  intro g hg
  simpa using List.find?_eq_none.1 h g hg

theorem find?_support (B : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    ((B.map support).find? fun g => decide (adeg m g ≤ adeg m p.support)) =
      (B.find? fun g => decide (m.degree g ≤ m.degree p)).map support := by
  rw [List.find?_map]; rfl

theorem light_step {s t : State (MvPolynomial σ K)} (hs : Light m s) (h : step m s = some t) :
    Light m t ∧ t.map support ∈ anext m (s.map support) := by
  obtain ⟨B, Q, φ⟩ := s
  obtain ⟨hB, hr⟩ := hs
  cases φ with
  | idle =>
    cases Q with
    | nil => simp [step] at h
    | cons ij q =>
      obtain ⟨i, j⟩ := ij
      simp only [step, Option.some.injEq] at h
      subst h
      refine ⟨⟨hB, by simp⟩, ?_⟩
      simp only [State.map, Phase.map, anext, Finset.mem_image, Finset.mem_powerset, getD_support]
      exact ⟨_, support_sPolynomial_subset m _ _, by simp⟩
  | div i j p r =>
    simp only at hr
    by_cases hp : p = 0
    · subst hp
      by_cases hr0 : r = 0
      · subst hr0
        simp only [step, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨⟨hB, trivial⟩, ?_⟩
        simp [State.map, Phase.map, anext]
      · simp only [step, ite_true, hr0, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨⟨fun g hg => ?_, trivial⟩, ?_⟩
        · rcases List.mem_append.1 hg with hg | hg
          · exact hB g hg
          · rw [List.mem_singleton.1 hg]; exact normalize_ne_zero m hr0
        · have hsr : r.support ≠ ∅ := by simpa [support_eq_empty] using hr0
          have hguard : ∀ g ∈ B, ¬ adeg m g.support ≤ adeg m r.support :=
            fun g hg => hr _ (m.degree_mem_support hr0) g hg
          simp only [State.map, Phase.map, anext, support_zero, ite_true, hsr, ite_false,
            List.map_append, List.map_cons, List.map_nil, support_normalize m hr0,
            List.length_map, List.forall_mem_map]
          split_ifs with hc
          · exact Finset.mem_singleton_self _
          · exact absurd hguard hc
    · have hsp : p.support ≠ ∅ := by simpa [support_eq_empty] using hp
      cases hf : B.find? fun g => decide (m.degree g ≤ m.degree p) with
      | some g =>
        obtain ⟨hgB, hgp⟩ := find?_degree_some m hf
        simp only [step, hp, ite_false, hf, Option.some.injEq] at h
        subst h
        refine ⟨⟨hB, hr⟩, ?_⟩
        simp only [State.map, Phase.map, anext, hsp, ite_false, find?_support, hf, Option.map_some,
          Finset.mem_image, Finset.mem_powerset]
        exact ⟨_, support_reduceBy_subset m (hB g hgB) hgp, rfl⟩
      | none =>
        have hnone := find?_degree_none m hf
        simp only [step, hp, ite_false, hf, Option.some.injEq] at h
        subst h
        refine ⟨⟨hB, fun x hx g hg => ?_⟩, ?_⟩
        · rcases Finset.mem_insert.1 (support_add_leadingTerm_subset m p r hx) with rfl | hx
          · exact hnone g hg
          · exact hr x hx g hg
        · simp only [State.map, Phase.map, anext, hsp, ite_false, find?_support, hf, Option.map_none,
            Finset.mem_image, Finset.mem_powerset]
          refine ⟨_, support_add_leadingTerm_subset m p r, ?_⟩
          rw [support_sub_leadingTerm, degree_eq_adeg]

theorem advance_of_none {s : State (MvPolynomial σ K)} (h : step m s = none) :
    advance m s = s := by
  simp [advance, h]

theorem light_advance {s : State (MvPolynomial σ K)} (hs : Light m s) : Light m (advance m s) := by
  cases h : step m s with
  | none => rwa [advance_of_none m h]
  | some t => simp only [advance, h, Option.getD_some]; exact (light_step m hs h).1

theorem light_iterate {s : State (MvPolynomial σ K)} (hs : Light m s) (n : ℕ) :
    Light m ((advance m)^[n] s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (light_advance m hs)

variable [Finite σ]

theorem halts {s : State (MvPolynomial σ K)} (hs : Light m s) (n : ℕ)
    (hn : height (anext_wf m) (s.map support) ≤ n) : step m ((advance m)^[n] s) = none := by
  induction n generalizing s with
  | zero =>
    cases h : step m s with
    | none => exact h
    | some t =>
      have := height_lt (anext_wf m) (light_step m hs h).2
      omega
  | succ n ih =>
    cases h : step m s with
    | none =>
      rw [Function.iterate_fixed (advance_of_none m h)]
      exact h
    | some t =>
      have ht := light_step m hs h
      have hadv : advance m s = t := by simp [advance, h]
      rw [Function.iterate_succ_apply, hadv]
      exact ih ht.1 (by have := height_lt (anext_wf m) ht.2; omega)

theorem iterate_mem_reach {s : State (MvPolynomial σ K)} (hs : Light m s) (n : ℕ) :
    ((advance m)^[n] s).map support ∈ reach (anext_wf m) (s.map support) := by
  induction n generalizing s with
  | zero => exact mem_reach_self _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : step m s with
    | none => rw [advance_of_none m h]; exact ih hs
    | some t =>
      have ht := light_step m hs h
      have hadv : advance m s = t := by simp [advance, h]
      rw [hadv]
      exact reach_subset (anext_wf m) ht.2 (ih ht.1)

end Simulation

/-- All polynomials stored in a state. -/
def State.polys {P : Type*} (s : State P) : List P :=
  s.basis ++ match s.phase with
    | .idle => []
    | .div _ _ p r => [p, r]

theorem State.polys_map {P Q : Type*} (f : P → Q) (s : State P) :
    (s.map f).polys = s.polys.map f := by
  obtain ⟨B, Q, φ⟩ := s
  cases φ <;> simp [State.map, Phase.map, State.polys]

/-- Every monomial occurring in an abstract state. -/
def State.monomials (s : State (Finset (σ →₀ ℕ))) : Finset (σ →₀ ℕ) := s.polys.toFinset.biUnion id

/-- Lists of at most `k` supports inside `S`. -/
def format (k : ℕ) (S : Finset (σ →₀ ℕ)) : Set (List (Finset (σ →₀ ℕ))) :=
  {l | l.length ≤ k ∧ ∀ s ∈ l, s ⊆ S}

theorem format_finite (k : ℕ) (S : Finset (σ →₀ ℕ)) : (format (σ := σ) k S).Finite := by
  refine ((List.finite_length_le (α := {x // x ∈ S.powerset}) k).image
    (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hS⟩
  refine ⟨l.attach.map fun s => ⟨s.1, Finset.mem_powerset.2 (hS s.1 s.2)⟩, ?_, ?_⟩
  · simpa using hl
  · simp [List.map_map, Function.comp_def]

/-- **Lemma 9.4.** For at most `k` generators supported in `S` there are one bound `M` on the
number of steps and one finite set `U` of monomials, valid for every field and every choice of
coefficients, zero leading coefficients included. -/
theorem exists_uniform_bound [Finite σ] (k : ℕ) (S : Finset (σ →₀ ℕ)) :
    ∃ (M : ℕ) (U : Finset (σ →₀ ℕ)), ∀ (K : Type*) [Field K] (gens : List (MvPolynomial σ K)),
      gens.length ≤ k → (∀ g ∈ gens, g.support ⊆ S) →
      step m ((advance m)^[M] (initial m gens)) = none ∧
      ∀ n, ∀ p ∈ ((advance m)^[n] (initial m gens)).polys, p.support ⊆ U := by
  set T := ((format_finite (σ := σ) k S).image absInit).toFinset
  refine ⟨T.sup (height (anext_wf m)),
    (T.biUnion (reach (anext_wf m))).biUnion State.monomials, ?_⟩
  intro K _ gens hk hS
  have hT : (initial m gens).map support ∈ T := by
    rw [initial_map, Set.Finite.mem_toFinset]
    exact ⟨_, ⟨by simpa using hk, by simpa using hS⟩, rfl⟩
  refine ⟨halts m (light_initial m gens) _ (Finset.le_sup (f := height (anext_wf m)) hT),
    fun n p hp x hx => ?_⟩
  have hr := iterate_mem_reach m (light_initial m gens) n
  refine Finset.mem_biUnion.2 ⟨_, Finset.mem_biUnion.2 ⟨_, hT, hr⟩, ?_⟩
  refine Finset.mem_biUnion.2 ⟨p.support, ?_, hx⟩
  rw [List.mem_toFinset, State.polys_map]
  exact List.mem_map_of_mem hp

/-! ## Standard representations -/

section Correct

variable {K : Type*} [Field K]

/-- `f = ∑ qᵢ Bᵢ` and every product `X^a Bᵢ` occurring in it has degree at most `d`. -/
def StdRep (B : List (MvPolynomial σ K)) (f : MvPolynomial σ K) (d : m.syn) : Prop :=
  ∃ q : ℕ → MvPolynomial σ K, f = ∑ i ∈ Finset.range B.length, q i * B.getD i 0 ∧
    ∀ i < B.length, ∀ a ∈ (q i).support, m.toSyn (a + m.degree (B.getD i 0)) ≤ d

variable {m} {B : List (MvPolynomial σ K)} {f g : MvPolynomial σ K} {d : m.syn}

theorem StdRep.zero (B : List (MvPolynomial σ K)) (d : m.syn) : StdRep m B 0 d :=
  ⟨0, by simp, by simp⟩

theorem StdRep.add (hf : StdRep m B f d) (hg : StdRep m B g d) : StdRep m B (f + g) d := by
  obtain ⟨q, rfl, hq⟩ := hf
  obtain ⟨q', rfl, hq'⟩ := hg
  refine ⟨q + q', by simp [add_mul, Finset.sum_add_distrib], fun i hi a ha => ?_⟩
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hq i hi a h
  · exact hq' i hi a h

theorem StdRep.neg (hf : StdRep m B f d) : StdRep m B (-f) d := by
  obtain ⟨q, rfl, hq⟩ := hf
  exact ⟨-q, by simp [neg_mul, Finset.sum_neg_distrib], fun i hi a ha =>
    hq i hi a (by simpa using ha)⟩

theorem StdRep.sub (hf : StdRep m B f d) (hg : StdRep m B g d) : StdRep m B (f - g) d := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem StdRep.mono (hf : StdRep m B f d) {d' : m.syn} (hd : d ≤ d') : StdRep m B f d' := by
  obtain ⟨q, rfl, hq⟩ := hf
  exact ⟨q, rfl, fun i hi a ha => (hq i hi a ha).trans hd⟩

theorem StdRep.term {i : ℕ} (hi : i < B.length) (e : σ →₀ ℕ) (c : K)
    (he : m.toSyn (e + m.degree (B.getD i 0)) ≤ d) : StdRep m B (monomial e c * B.getD i 0) d := by
  refine ⟨fun k => if k = i then monomial e c else 0, ?_, fun k hk a ha => ?_⟩
  · simp [ite_mul, Finset.sum_ite_eq', Finset.mem_range.2 hi]
  · by_cases hki : k = i
    · subst hki
      simp only [ite_true] at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
      exact he
    · simp [hki] at ha

theorem StdRep.append (hf : StdRep m B f d) (C : List (MvPolynomial σ K)) :
    StdRep m (B ++ C) f d := by
  obtain ⟨q, rfl, hq⟩ := hf
  refine ⟨fun k => if k < B.length then q k else 0, ?_, fun i hi a ha => ?_⟩
  · symm
    rw [List.length_append]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right _ _))
      fun k _ hk => ?_).symm.trans (Finset.sum_congr rfl fun k hk => ?_)
    · simp [show ¬ k < B.length from fun h => hk (Finset.mem_range.2 h)]
    · have hk := Finset.mem_range.1 hk
      rw [List.getD_append _ _ _ _ hk]
      simp [hk]
  · by_cases hiB : i < B.length
    · simp only [hiB, ite_true] at ha
      rw [List.getD_append _ _ _ _ hiB]
      exact hq i hiB a ha
    · simp [hiB] at ha

theorem StdRep.mem_span (hf : StdRep m B f d) : f ∈ Ideal.span {x | x ∈ B} := by
  obtain ⟨q, rfl, -⟩ := hf
  refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
  rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
  exact List.getElem_mem _

/-- A standard representation bounded by the degree of `f` is a zero remainder. -/
theorem StdRep.isRemainder (hf : StdRep m B f (m.toSyn (m.degree f))) :
    m.IsRemainder f {x | x ∈ B} 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact isRemainder_zero_left_iff.2 rfl
  obtain ⟨q, hfq, hq⟩ := hf
  let b : Fin B.length → {x | x ∈ B} := fun i => ⟨B[i], List.getElem_mem _⟩
  let G : {x | x ∈ B} →₀ MvPolynomial σ K := ∑ i, Finsupp.single (b i) (q i)
  refine isRemainder_iff.2 ⟨⟨G, ?_, fun c => ?_⟩, by simp⟩
  · rw [add_zero, hfq, map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single, smul_eq_mul, List.getD_eq_getElem _ _ i.2]
    rfl
  · have hGc : G c = ∑ i, if b i = c then q i else 0 := by
      simp only [G, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rcases eq_or_ne (G c) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (c : MvPolynomial σ K) 0 with hc0 | hc0
    · simp [hc0]
    rw [toWithBotSyn_withBotDegree_add_le_iff hc0 h0 hf0]
    have hdeg : m.degree (G c) ∈ (∑ i, if b i = c then q i else 0).support := by
      rw [← hGc]; exact m.degree_mem_support h0
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hdeg)
    by_cases hbi : b i = c
    · simp only [hbi, ite_true] at hi
      have h1 := hq i i.2 _ hi
      rw [List.getD_eq_getElem _ _ i.2] at h1
      have hc : (c : MvPolynomial σ K) = B[i] := by rw [← hbi]
      rw [hc, ← map_add, add_comm]
      exact h1
    · simp [hbi] at hi

variable (m) in
/-- The S-polynomial of the entries `i` and `j`. -/
def spoly (B : List (MvPolynomial σ K)) (i j : ℕ) : MvPolynomial σ K :=
  m.sPolynomial (B.getD i 0) (B.getD j 0)

/-- The pair being divided. -/
def Phase.pair {P : Type*} : Phase P → Option (ℕ × ℕ)
  | .idle => none
  | .div i j _ _ => some (i, j)

variable (m) in
/-- Invariant of the procedure for the ideal `J`. Every pair is queued, being divided, or has a
standard representation of its S-polynomial. During division `S = p + r + ∑ qᵢ Bᵢ`. -/
structure Inv (J : Ideal (MvPolynomial σ K)) (s : State (MvPolynomial σ K)) : Prop where
  light : Light m s
  span : Ideal.span {x | x ∈ s.basis} = J
  queue : ∀ ij ∈ s.queue, ij.1 < ij.2 ∧ ij.2 < s.basis.length
  cover : ∀ i j, i < j → j < s.basis.length → (i, j) ∈ s.queue ∨ s.phase.pair = some (i, j) ∨
    StdRep m s.basis (spoly m s.basis i j) (m.toSyn (m.degree (spoly m s.basis i j)))
  div : ∀ i j p r, s.phase = .div i j p r → i < j ∧ j < s.basis.length ∧
    StdRep m s.basis (spoly m s.basis i j - p - r) (m.toSyn (m.degree (spoly m s.basis i j))) ∧
    m.toSyn (m.degree p) ≤ m.toSyn (m.degree (spoly m s.basis i j)) ∧
    ∀ x ∈ r.support, m.toSyn x ≤ m.toSyn (m.degree (spoly m s.basis i j))

theorem toSyn_degree_le_of_support {p : MvPolynomial σ K} {e : m.syn}
    (h : ∀ x ∈ p.support, m.toSyn x ≤ e) : m.toSyn (m.degree p) ≤ e := by
  rw [degree_eq_adeg, adeg, AddEquiv.apply_symm_apply]
  exact Finset.sup_le h

theorem spoly_append {B C : List (MvPolynomial σ K)} {i j : ℕ} (hi : i < B.length)
    (hj : j < B.length) : spoly m (B ++ C) i j = spoly m B i j := by
  simp only [spoly, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

theorem getD_mem_span {B : List (MvPolynomial σ K)} {i : ℕ} (hi : i < B.length) :
    B.getD i 0 ∈ Ideal.span {x | x ∈ B} := by
  rw [List.getD_eq_getElem _ _ hi]
  exact Ideal.subset_span (List.getElem_mem _)

theorem inv_initial (gens : List (MvPolynomial σ K)) :
    Inv m (Ideal.span {x | x ∈ gens}) (initial m gens) := by
  refine ⟨light_initial m gens, ?_, fun ij h => ?_, fun i j hij hj => ?_, fun i j p r h => ?_⟩
  · simp only [initial]
    apply le_antisymm
    · refine Ideal.span_le.2 fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_filter.1 hg).1)
    · refine Ideal.span_le.2 fun g hg => ?_
      by_cases hg0 : g = 0
      · subst hg0; exact Ideal.zero_mem _
      · have hmem : normalize m g ∈ ((gens.filter fun g => g ≠ 0).map (normalize m)) :=
          List.mem_map_of_mem (List.mem_filter.2 ⟨hg, by simpa using hg0⟩)
        have hc : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hg0
        have : g = C (m.leadingCoeff g) * normalize m g := by
          rw [normalize, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span hmem)
  · exact mem_initQueue.1 h
  · exact Or.inl (mem_initQueue.2 ⟨hij, hj⟩)
  · simp [initial] at h

theorem inv_step {J : Ideal (MvPolynomial σ K)} {s t : State (MvPolynomial σ K)}
    (hs : Inv m J s) (h : step m s = some t) : Inv m J t := by
  have hlight := (light_step m hs.light h).1
  obtain ⟨B, Q, φ⟩ := s
  obtain ⟨-, hspan, hQ, hcover, hdiv⟩ := hs
  simp only at hspan hQ hcover hdiv
  cases φ with
  | idle =>
    cases Q with
    | nil => simp [step] at h
    | cons ij q =>
      obtain ⟨i, j⟩ := ij
      simp only [step, Option.some.injEq] at h
      subst h
      have hij := hQ (i, j) List.mem_cons_self
      refine ⟨hlight, hspan, fun ij h => hQ ij (List.mem_cons_of_mem _ h), fun i' j' h1 h2 => ?_,
        fun i' j' p r h => ?_⟩
      · rcases hcover i' j' h1 h2 with h | h | h
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inr (Or.inl (by simp [Phase.pair, h]))
          · exact Or.inl h
        · simp [Phase.pair] at h
        · exact Or.inr (Or.inr h)
      · simp only [Phase.div.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨hij.1, hij.2, ?_, le_rfl, by simp⟩
        simp only [spoly, sub_self]
        exact StdRep.zero B _
  | div i j p r =>
    obtain ⟨hij, hj, hstd, hp, hr⟩ := hdiv i j p r rfl
    set S := spoly m B i j with hS
    by_cases hp0 : p = 0
    · subst hp0
      by_cases hr0 : r = 0
      · subst hr0
        simp only [step, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨hlight, hspan, hQ, fun i' j' h1 h2 => ?_, fun i' j' p r h => by simp at h⟩
        rcases hcover i' j' h1 h2 with h | h | h
        · exact Or.inl h
        · simp only [Phase.pair, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr (Or.inr (by simpa using hstd))
        · exact Or.inr (Or.inr h)
      · simp only [step, ite_true, hr0, ite_false, Option.some.injEq] at h
        subst h
        set r' := normalize m r
        have hrspan : r ∈ Ideal.span {x | x ∈ B} := by
          have hSmem : S ∈ Ideal.span {x | x ∈ B} :=
            sPolynomial_mem_ideal (getD_mem_span (hij.trans hj)) (getD_mem_span hj)
          have := Ideal.sub_mem _ hSmem hstd.mem_span
          simpa using this
        have hr'span : r' ∈ Ideal.span {x | x ∈ B} := Ideal.mul_mem_left _ _ hrspan
        have hlen : (B ++ [r']).length = B.length + 1 := by simp
        refine ⟨hlight, ?_, fun ij h => ?_, fun i' j' h1 h2 => ?_, fun i' j' p r h => by simp at h⟩
        · simp only
          rw [← hspan, show {x | x ∈ B ++ [r']} = insert r' {x | x ∈ B} by
            ext x; simp [or_comm]]
          exact Submodule.span_insert_eq_span hr'span
        · simp only [List.mem_append] at h
          rcases h with h | h
          · have := hQ ij h; simp only [List.length_append, List.length_singleton]; omega
          · have := mem_pairs.1 h; simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton] at h2
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
          · rw [spoly_append (h1.trans h2) h2]
            rcases hcover i' j' h1 h2 with h | h | h
            · exact Or.inl (List.mem_append_left _ h)
            · simp only [Phase.pair, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine Or.inr (Or.inr ?_)
              have hc : m.leadingCoeff r ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hr0
              have hsum : S = (S - 0 - r) + monomial 0 (m.leadingCoeff r) * r' := by
                simp only [r', normalize, monomial_zero']
                rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
                ring
              have hget : (B ++ [r']).getD B.length 0 = r' := by
                rw [List.getD_append_right B [r'] 0 B.length le_rfl, Nat.sub_self]; rfl
              have hb : m.toSyn (0 + m.degree ((B ++ [r']).getD B.length 0)) ≤
                  m.toSyn (m.degree S) := by
                rw [hget, zero_add, degree_eq_adeg m r', support_normalize m hr0,
                  ← degree_eq_adeg]
                exact hr _ (m.degree_mem_support hr0)
              have ht := StdRep.term (i := B.length) (by simp) 0 (m.leadingCoeff r) hb
              rw [hget] at ht
              have key := (hstd.append [r']).add ht
              rw [← hsum] at key
              rw [← hS]
              exact key
            · exact Or.inr (Or.inr (h.append [r']))
          · exact Or.inl (List.mem_append_right _ (mem_pairs.2 ⟨h1, rfl⟩))
    · cases hf : B.find? fun g => decide (m.degree g ≤ m.degree p) with
      | some g =>
        obtain ⟨hgB, hgp⟩ := find?_degree_some m hf
        simp only [step, hp0, ite_false, hf, Option.some.injEq] at h
        subst h
        refine ⟨hlight, hspan, hQ, fun i' j' h1 h2 => hcover i' j' h1 h2,
          fun i' j' p' r' h => ?_⟩
        simp only [Phase.div.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hgB
        have hgk : B[k] = B.getD k 0 := (List.getD_eq_getElem _ _ hk).symm
        refine ⟨hij, hj, ?_, ?_, hr⟩
        · have heq : S - reduceBy m p B[k] - r = (S - p - r) +
              monomial (m.degree p - m.degree B[k]) (m.leadingCoeff p / m.leadingCoeff B[k]) *
                B.getD k 0 := by
            rw [reduceBy, hgk]; ring
          rw [heq]
          refine hstd.add (StdRep.term hk _ _ ?_)
          rw [← hgk, tsub_add_cancel_of_le hgp]
          exact hp
        · refine le_trans (toSyn_degree_le_of_support fun x hx => ?_) hp
          exact le_of_lt (Finset.mem_filter.1 (support_reduceBy_subset m
            (hlight.1 _ (List.getElem_mem hk)) hgp hx)).2
      | none =>
        have hnone := find?_degree_none m hf
        simp only [step, hp0, ite_false, hf, Option.some.injEq] at h
        subst h
        refine ⟨hlight, hspan, hQ, fun i' j' h1 h2 => hcover i' j' h1 h2,
          fun i' j' p' r' h => ?_⟩
        simp only [Phase.div.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨hij, hj, ?_, ?_, fun x hx => ?_⟩
        · have heq : S - (p - m.leadingTerm p) - (r + m.leadingTerm p) = S - p - r := by ring
          rw [heq]; exact hstd
        · exact le_trans (m.degree_sub_leadingTerm_le p) hp
        · rcases Finset.mem_insert.1 (support_add_leadingTerm_subset m p r hx) with rfl | hx
          · exact hp
          · exact hr x hx

theorem inv_advance {J : Ideal (MvPolynomial σ K)} {s : State (MvPolynomial σ K)}
    (hs : Inv m J s) : Inv m J (advance m s) := by
  cases h : step m s with
  | none => rwa [advance_of_none m h]
  | some t => simp only [advance, h, Option.getD_some]; exact inv_step hs h

theorem inv_iterate {J : Ideal (MvPolynomial σ K)} {s : State (MvPolynomial σ K)}
    (hs : Inv m J s) (n : ℕ) : Inv m J ((advance m)^[n] s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (inv_advance hs)

theorem step_eq_none {s : State (MvPolynomial σ K)} (h : step m s = none) :
    s.phase = .idle ∧ s.queue = [] := by
  obtain ⟨B, Q, φ⟩ := s
  cases φ with
  | idle => cases Q with
    | nil => exact ⟨rfl, rfl⟩
    | cons ij q => simp [step] at h
  | div i j p r =>
    simp only [step] at h
    split_ifs at h
    split at h <;> simp at h

/-- **Buchberger's criterion** applied at a terminal state. -/
theorem isGroebnerBasis_of_inv {J : Ideal (MvPolynomial σ K)} {s : State (MvPolynomial σ K)}
    (hs : Inv m J s) (h : step m s = none) : m.IsGroebnerBasis {x | x ∈ s.basis} J := by
  obtain ⟨hidle, hQ⟩ := step_eq_none h
  rw [← hs.span]
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
    (fun g _ hg => m.isUnit_leadingCoeff.2 hg) fun g₁ hg₁ g₂ hg₂ => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show g₁ ∈ s.basis from hg₁)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (show g₂ ∈ s.basis from hg₂)
  have hrep : ∀ a b (ha : a < s.basis.length) (hb : b < s.basis.length), a < b →
      StdRep m s.basis (m.sPolynomial s.basis[a] s.basis[b])
        (m.toSyn (m.degree (m.sPolynomial s.basis[a] s.basis[b]))) := by
    intro a b ha hb hab
    rcases hs.cover a b hab hb with h | h | h
    · simp [hQ] at h
    · simp [hidle, Phase.pair] at h
    · rwa [spoly, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hrep i j hi hj hij).isRemainder
  · rw [sPolynomial_self]; exact isRemainder_zero_left_iff.2 rfl
  · rw [sPolynomial_antisymm]
    refine StdRep.isRemainder ?_
    rw [degree_neg]
    exact (hrep j i hj hi hij).neg

end Correct

/-! ## The output -/

section Final

variable {K : Type*} [Field K] [Finite σ]

/-- The terminal state, reached within the height of the abstract start. -/
def final (gens : List (MvPolynomial σ K)) : State (MvPolynomial σ K) :=
  (advance m)^[height (anext_wf m) (absInit (gens.map support))] (initial m gens)

theorem step_final (gens : List (MvPolynomial σ K)) : step m (final m gens) = none :=
  halts m (light_initial m gens) _ (by rw [initial_map])

theorem inv_final (gens : List (MvPolynomial σ K)) :
    Inv m (Ideal.span {x | x ∈ gens}) (final m gens) :=
  inv_iterate (inv_initial gens) _

/-- The output is a Gröbner basis of the ideal generated by the input. -/
theorem isGroebnerBasis_final (gens : List (MvPolynomial σ K)) :
    m.IsGroebnerBasis {x | x ∈ (final m gens).basis} (Ideal.span {x | x ∈ gens}) :=
  isGroebnerBasis_of_inv (inv_final m gens) (step_final m gens)

theorem final_ne_zero (gens : List (MvPolynomial σ K)) : ∀ g ∈ (final m gens).basis, g ≠ 0 :=
  (inv_final m gens).light.1

omit [Finite σ] in
theorem iterate_stable {s : State (MvPolynomial σ K)} {a b : ℕ}
    (ha : step m ((advance m)^[a] s) = none) (hab : a ≤ b) :
    (advance m)^[b] s = (advance m)^[a] s := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed (advance_of_none m ha)]

/-- Any terminal iterate is the output. -/
theorem final_eq_iterate {gens : List (MvPolynomial σ K)} {n : ℕ}
    (h : step m ((advance m)^[n] (initial m gens)) = none) :
    final m gens = (advance m)^[n] (initial m gens) := by
  rw [final, iterate_stable m (step_final m gens) (le_max_left _ n) |>.symm.trans
    (iterate_stable m h (le_max_right _ n))]

end Final

/-! ## Elimination in the lexicographic order (Section 9.6) -/

section Lex

variable {K : Type*} [Field K] [LinearOrder σ] [WellFoundedGT σ] [Finite σ]

/-- The first output entry in the variable `v` alone, as a univariate polynomial. -/
def eliminant (v : σ) (gens : List (MvPolynomial σ K)) : Polynomial K :=
  match (final lex gens).basis.find?
      (fun g => decide (g ∈ Set.range (rename (fun _ : Unit => v)))) with
  | some g => uniqueAlgEquiv K Unit (Function.invFun (rename (fun _ : Unit => v)) g)
  | none => 0

omit [LinearOrder σ] [WellFoundedGT σ] [Finite σ] in
theorem rename_symm_uniqueAlgEquiv (v : σ) (f : Polynomial K) :
    rename (fun _ : Unit => v) ((uniqueAlgEquiv K Unit).symm f) = Polynomial.aeval (X v) f := by
  have : (rename (fun _ : Unit => v)).comp (uniqueAlgEquiv K Unit).symm.toAlgHom =
      Polynomial.aeval (X v) := by
    apply Polynomial.algHom_ext
    simp
  exact congrArg (fun φ : Polynomial K →ₐ[K] MvPolynomial σ K => φ f) this

theorem aeval_uniqueAlgEquiv {L : Type*} [CommRing L] [Algebra K L] (a : L)
    (g : MvPolynomial Unit K) :
    Polynomial.aeval a (uniqueAlgEquiv K Unit g) = aeval (fun _ => a) g := by
  have : (Polynomial.aeval a).comp (uniqueAlgEquiv K Unit).toAlgHom = aeval fun _ => a := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact congrArg (fun φ : MvPolynomial Unit K →ₐ[K] L => φ g) this

/-- If the ideal contains a nonzero polynomial in the last variable `v`, the lexicographic output
contains a nonzero polynomial in `v` alone (elimination theorem of TauCeti). -/
theorem exists_mem_final_rename {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens}) :
    ∃ g : MvPolynomial Unit K, g ≠ 0 ∧ rename (fun _ : Unit => v) g ∈ (final lex gens).basis := by
  obtain ⟨f, hf0, hfJ⟩ := hJ
  have he : StrictMono fun _ : Unit => v := fun a b h => absurd h (by simp)
  have hup : IsUpperSet (Set.range fun _ : Unit => v) := by
    rintro a b hab ⟨_, rfl⟩
    exact ⟨(), le_antisymm hab (hv b)⟩
  have hGB := (isGroebnerBasis_final lex gens).comap_rename_lex he hup
  have hmem : (uniqueAlgEquiv K Unit).symm f ∈
      (Ideal.span {x | x ∈ gens}).comap (rename fun _ : Unit => v) := by
    rw [Ideal.mem_comap, rename_symm_uniqueAlgEquiv]
    exact hfJ
  have hne : (uniqueAlgEquiv K Unit).symm f ≠ 0 :=
    (map_ne_zero_iff _ (uniqueAlgEquiv K Unit).symm.injective).2 hf0
  obtain ⟨g, hg, hg0, -⟩ := hGB.exists_degree_le_degree hmem hne
  exact ⟨g, hg0, hg⟩

/-- The eliminant is a nonzero univariate image of an output entry. -/
theorem eliminant_spec {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens}) :
    ∃ g : MvPolynomial Unit K, g ≠ 0 ∧ rename (fun _ : Unit => v) g ∈ (final lex gens).basis ∧
      eliminant v gens = uniqueAlgEquiv K Unit g := by
  have hinj : Function.Injective (rename (R := K) fun _ : Unit => v) :=
    rename_injective _ fun a b _ => Subsingleton.elim a b
  cases hf : (final lex gens).basis.find?
      (fun g => decide (g ∈ Set.range (rename (fun _ : Unit => v)))) with
  | none =>
    obtain ⟨g, -, hg⟩ := exists_mem_final_rename hv hJ
    have := List.find?_eq_none.1 hf _ hg
    simp at this
  | some g =>
    have hgB := List.mem_of_find?_eq_some hf
    have hg : g ∈ Set.range (rename (R := K) fun _ : Unit => v) := by
      simpa using List.find?_some hf
    have hinv := Function.invFun_eq hg
    refine ⟨Function.invFun (rename fun _ : Unit => v) g, fun h0 => ?_, ?_, ?_⟩
    · rw [h0, map_zero] at hinv
      exact final_ne_zero lex gens g hgB hinv.symm
    · rw [hinv]; exact hgB
    · simp only [eliminant, hf]

theorem eliminant_ne_zero {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens}) :
    eliminant v gens ≠ 0 := by
  obtain ⟨g, hg0, -, heq⟩ := eliminant_spec hv hJ
  rw [heq]
  exact (map_ne_zero_iff _ (uniqueAlgEquiv K Unit).injective).2 hg0

theorem eliminant_mem {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens}) :
    Polynomial.aeval (X v) (eliminant v gens) ∈ Ideal.span {x | x ∈ gens} := by
  obtain ⟨g, -, hgB, heq⟩ := eliminant_spec hv hJ
  rw [heq, ← rename_symm_uniqueAlgEquiv, AlgEquiv.symm_apply_apply]
  exact (isGroebnerBasis_final lex gens).subset hgB

/-- The eliminant vanishes at the `v`-coordinate of every common zero of the input. -/
theorem aeval_eliminant {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens})
    {L : Type*} [CommRing L] [Algebra K L] {z : σ → L} (hz : ∀ g ∈ gens, aeval z g = 0) :
    Polynomial.aeval (z v) (eliminant v gens) = 0 := by
  have hker : Ideal.span {x | x ∈ gens} ≤ RingHom.ker (aeval z : MvPolynomial σ K →ₐ[K] L) :=
    Ideal.span_le.2 fun g hg => hz g hg
  have h := hker (eliminant_mem hv hJ)
  rw [RingHom.mem_ker] at h
  rw [← h]
  obtain ⟨g, -, -, heq⟩ := eliminant_spec hv hJ
  rw [heq, ← rename_symm_uniqueAlgEquiv, AlgEquiv.symm_apply_apply, aeval_uniqueAlgEquiv]
  change _ = aeval z (rename _ g)
  rw [aeval_rename]
  rfl

/-- A common zero in a nontrivial algebra forces positive degree. -/
theorem natDegree_eliminant_pos {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens})
    {L : Type*} [CommRing L] [Nontrivial L] [Algebra K L] {z : σ → L}
    (hz : ∀ g ∈ gens, aeval z g = 0) : 0 < (eliminant v gens).natDegree := by
  by_contra h0
  rw [Nat.not_lt, Nat.le_zero] at h0
  have h := aeval_eliminant hv hJ hz
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at h
  have hc : (eliminant v gens).coeff 0 ≠ 0 := by
    intro hc
    apply eliminant_ne_zero hv hJ
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  exact hc ((algebraMap K L).injective (by rw [h, map_zero]))

/-- The degree of the eliminant is bounded by the `v`-exponents of the output supports. -/
theorem natDegree_eliminant_le {v : σ} (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens})
    {U : Finset (σ →₀ ℕ)} (hU : ∀ p ∈ (final lex gens).polys, p.support ⊆ U) :
    (eliminant v gens).natDegree ≤ U.sup fun d => d v := by
  obtain ⟨g, -, hgB, heq⟩ := eliminant_spec hv hJ
  rw [heq, Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_uniqueAlgEquiv]
  by_contra hc
  have hsupp : Finsupp.mapDomain (fun _ : Unit => v) (Finsupp.single default N) ∈
      (rename (fun _ : Unit => v) g).support := by
    rw [support_rename_of_injective (fun a b _ => Subsingleton.elim a b)]
    exact Finset.mem_image_of_mem _ (mem_support_iff.2 hc)
  have hmem := hU _ (List.mem_append_left _ hgB) hsupp
  have := Finset.le_sup (f := fun d : σ →₀ ℕ => d v) hmem
  simp only [Finsupp.mapDomain_single, Finsupp.single_eq_same] at this
  exact absurd hN (not_lt.2 (by exact_mod_cast this))

/-- **Lemma 9.4 for the eliminant.** For at most `k` generators supported in `S`, one number of
steps and one degree bound serve every field and every coefficient vector. -/
theorem exists_uniform_eliminant {v : σ} (hv : ∀ x, x ≤ v) (k : ℕ) (S : Finset (σ →₀ ℕ)) :
    ∃ M D : ℕ, ∀ (K : Type*) [Field K] (gens : List (MvPolynomial σ K)),
      gens.length ≤ k → (∀ g ∈ gens, g.support ⊆ S) →
      final lex gens = (advance lex)^[M] (initial lex gens) ∧
      ((∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens}) →
        (eliminant v gens).natDegree ≤ D) := by
  obtain ⟨M, U, h⟩ := exists_uniform_bound (lex : MonomialOrder σ) k S
  refine ⟨M, U.sup fun d => d v, fun K _ gens hk hS => ?_⟩
  have hfin := final_eq_iterate lex (h K gens hk hS).1
  refine ⟨hfin, fun hJ => natDegree_eliminant_le hv hJ fun p hp => ?_⟩
  rw [hfin] at hp
  exact (h K gens hk hS).2 M p hp

end Lex

/-! ## Specialization -/

/-- Substituting values into fixed parametric generators: the number of steps and the occurring
monomials are bounded independently of the substituted values, even when leading coefficients
vanish. -/
theorem exists_uniform_bound_map [Finite σ] {R : Type*} [CommRing R]
    (F : List (MvPolynomial σ R)) :
    ∃ (M : ℕ) (U : Finset (σ →₀ ℕ)), ∀ (K : Type*) [Field K] (φ : R →+* K),
      final m (F.map (map φ)) = (advance m)^[M] (initial m (F.map (map φ))) ∧
      ∀ n, ∀ p ∈ ((advance m)^[n] (initial m (F.map (map φ)))).polys, p.support ⊆ U := by
  obtain ⟨M, U, h⟩ := exists_uniform_bound m F.length ((F.map support).toFinset.biUnion id)
  have hS : ∀ (K : Type _) [Field K] (φ : R →+* K), ∀ g ∈ F.map (map φ),
      g.support ⊆ (F.map support).toFinset.biUnion id := by
    intro K _ φ g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    exact (support_map_subset _ _).trans
      (Finset.subset_biUnion_of_mem id (List.mem_toFinset.2 (List.mem_map_of_mem hf)))
  refine ⟨M, U, fun K _ φ => ⟨final_eq_iterate m (h K _ (by simp) (hS K φ)).1,
    (h K _ (by simp) (hS K φ)).2⟩⟩

/-! ## Each coordinate of `Fin (n + 1)` -/

section Coordinates

variable {K : Type*} [Field K] {n : ℕ}

/-- Coordinate `i` is moved to the last, smallest variable before elimination. -/
def eliminantAt (i : Fin (n + 1)) (gens : List (MvPolynomial (Fin (n + 1)) K)) : Polynomial K :=
  eliminant (Fin.last n) (gens.map (rename (Equiv.swap i (Fin.last n))))

theorem hyp_swap {i : Fin (n + 1)} {gens : List (MvPolynomial (Fin (n + 1)) K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ gens}) :
    ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X (Fin.last n)) f ∈
      Ideal.span {x | x ∈ gens.map (rename (Equiv.swap i (Fin.last n)))} := by
  obtain ⟨f, hf0, hf⟩ := hJ
  refine ⟨f, hf0, ?_⟩
  have h := Ideal.mem_map_of_mem (rename (R := K) (Equiv.swap i (Fin.last n))) hf
  rw [Ideal.map_span] at h
  have hset : (rename (R := K) (Equiv.swap i (Fin.last n))) '' {x | x ∈ gens} =
      {x | x ∈ gens.map (rename (Equiv.swap i (Fin.last n)))} := by
    ext x; simp
  rw [hset, ← Polynomial.aeval_algHom_apply, rename_X, Equiv.swap_apply_left] at h
  exact h

theorem eliminantAt_ne_zero {i : Fin (n + 1)} {gens : List (MvPolynomial (Fin (n + 1)) K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ gens}) :
    eliminantAt i gens ≠ 0 :=
  eliminant_ne_zero (fun x => Fin.le_last x) (hyp_swap hJ)

/-- The eliminant of coordinate `i` vanishes at the `i`-th coordinate of each common zero. -/
theorem aeval_eliminantAt {i : Fin (n + 1)} {gens : List (MvPolynomial (Fin (n + 1)) K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ gens})
    {L : Type*} [CommRing L] [Algebra K L] {z : Fin (n + 1) → L}
    (hz : ∀ g ∈ gens, aeval z g = 0) : Polynomial.aeval (z i) (eliminantAt i gens) = 0 := by
  have hz' : ∀ g ∈ gens.map (rename (Equiv.swap i (Fin.last n))),
      aeval (z ∘ Equiv.swap i (Fin.last n)) g = 0 := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    rw [aeval_rename]
    convert hz g₀ hg₀ using 3
    funext x
    simp [Equiv.swap_apply_self]
  have := aeval_eliminant (fun x => Fin.le_last x) (hyp_swap hJ) hz'
  rwa [Function.comp_apply, Equiv.swap_apply_right] at this

theorem natDegree_eliminantAt_pos {i : Fin (n + 1)} {gens : List (MvPolynomial (Fin (n + 1)) K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ gens})
    {L : Type*} [CommRing L] [Nontrivial L] [Algebra K L] {z : Fin (n + 1) → L}
    (hz : ∀ g ∈ gens, aeval z g = 0) : 0 < (eliminantAt i gens).natDegree := by
  have hz' : ∀ g ∈ gens.map (rename (Equiv.swap i (Fin.last n))),
      aeval (z ∘ Equiv.swap i (Fin.last n)) g = 0 := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    rw [aeval_rename]
    convert hz g₀ hg₀ using 3
    funext x
    simp [Equiv.swap_apply_self]
  exact natDegree_eliminant_pos (fun x => Fin.le_last x) (hyp_swap hJ) hz'

theorem support_rename_swap_subset (i : Fin (n + 1)) {S : Finset (Fin (n + 1) →₀ ℕ)}
    {g : MvPolynomial (Fin (n + 1)) K} (hg : g.support ⊆ S) :
    (rename (Equiv.swap i (Fin.last n)) g).support ⊆
      S.image (Finsupp.mapDomain (Equiv.swap i (Fin.last n))) := by
  rw [support_rename_of_injective (Equiv.swap i (Fin.last n)).injective]
  exact Finset.image_subset_image hg

/-- **Uniform bounds for all coordinates.** -/
theorem exists_uniform_eliminantAt (k : ℕ) (S : Finset (Fin (n + 1) →₀ ℕ)) :
    ∃ M D : ℕ, ∀ (K : Type*) [Field K] (gens : List (MvPolynomial (Fin (n + 1)) K)),
      gens.length ≤ k → (∀ g ∈ gens, g.support ⊆ S) → ∀ i : Fin (n + 1),
      let gens' := gens.map (rename (Equiv.swap i (Fin.last n)))
      final lex gens' = (advance lex)^[M] (initial lex gens') ∧
      ((∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ gens}) →
        (eliminantAt i gens).natDegree ≤ D) := by
  have h := fun i : Fin (n + 1) => exists_uniform_eliminant (fun x => Fin.le_last x) k
    (S.image (Finsupp.mapDomain (Equiv.swap i (Fin.last n))))
  choose M D hMD using h
  refine ⟨Finset.univ.sup M, Finset.univ.sup D, fun K _ gens hk hS i => ?_⟩
  have hk' : (gens.map (rename (Equiv.swap i (Fin.last n)))).length ≤ k := by simpa using hk
  have hS' : ∀ g ∈ gens.map (rename (Equiv.swap i (Fin.last n))),
      g.support ⊆ S.image (Finsupp.mapDomain (Equiv.swap i (Fin.last n))) := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    exact support_rename_swap_subset i (hS g₀ hg₀)
  obtain ⟨hfin, hdeg⟩ := hMD i K _ hk' hS'
  refine ⟨?_, fun hJ => (hdeg (hyp_swap hJ)).trans (Finset.le_sup (f := D) (Finset.mem_univ i))⟩
  rw [hfin, iterate_stable lex (hfin ▸ step_final lex _)
    (Finset.le_sup (f := M) (Finset.mem_univ i))]

end Coordinates

/-! ## Arithmetic depth of the coefficients (input to Section 9.9) -/

section Arithmetic

variable {K : Type*} [Field K]

/-- Values obtained from `base`, `0` and `1` by `n` rounds of field operations. -/
def Reach (base : Set K) : ℕ → Set K
  | 0 => insert 0 (insert 1 base)
  | n + 1 => {x | ∃ a ∈ Reach base n, ∃ b ∈ Reach base n,
      x = a ∨ x = a + b ∨ x = a - b ∨ x = a * b ∨ x = a / b}

/-- All coefficients of the input. -/
def coeffs (gens : List (MvPolynomial σ K)) : Set K := {c | ∃ g ∈ gens, ∃ x, g.coeff x = c}

variable {base : Set K}

theorem Reach.succ_of_mem {n : ℕ} {a : K} (ha : a ∈ Reach base n) : a ∈ Reach base (n + 1) :=
  ⟨a, ha, a, ha, Or.inl rfl⟩

theorem Reach.mono {a b : ℕ} (hab : a ≤ b) : Reach base a ⊆ Reach base b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact fun x hx => Reach.succ_of_mem (ih hx)

theorem Reach.zero_mem : ∀ n, (0 : K) ∈ Reach base n
  | 0 => Set.mem_insert _ _
  | n + 1 => Reach.succ_of_mem (Reach.zero_mem n)

theorem Reach.add_mem {n : ℕ} {a b : K} (ha : a ∈ Reach base n) (hb : b ∈ Reach base n) :
    a + b ∈ Reach base (n + 1) := ⟨a, ha, b, hb, by tauto⟩

theorem Reach.sub_mem {n : ℕ} {a b : K} (ha : a ∈ Reach base n) (hb : b ∈ Reach base n) :
    a - b ∈ Reach base (n + 1) := ⟨a, ha, b, hb, by tauto⟩

theorem Reach.mul_mem {n : ℕ} {a b : K} (ha : a ∈ Reach base n) (hb : b ∈ Reach base n) :
    a * b ∈ Reach base (n + 1) := ⟨a, ha, b, hb, by tauto⟩

theorem Reach.div_mem {n : ℕ} {a b : K} (ha : a ∈ Reach base n) (hb : b ∈ Reach base n) :
    a / b ∈ Reach base (n + 1) := ⟨a, ha, b, hb, by tauto⟩

/-- Every coefficient of every stored polynomial lies in `Reach base n`. -/
def CoeffIn (base : Set K) (n : ℕ) (s : State (MvPolynomial σ K)) : Prop :=
  ∀ p ∈ s.polys, ∀ x, p.coeff x ∈ Reach base n

theorem coeff_monomial_mul_mem {n : ℕ} {e : σ →₀ ℕ} {c : K} {p : MvPolynomial σ K}
    (hc : c ∈ Reach base n) (hp : ∀ x, p.coeff x ∈ Reach base n) (x : σ →₀ ℕ) :
    (monomial e c * p).coeff x ∈ Reach base (n + 1) := by
  rw [coeff_monomial_mul']
  split_ifs
  · exact Reach.mul_mem hc (hp _)
  · exact Reach.zero_mem _

theorem coeff_sub_mem {n : ℕ} {p q : MvPolynomial σ K} (hp : ∀ x, p.coeff x ∈ Reach base n)
    (hq : ∀ x, q.coeff x ∈ Reach base n) (x : σ →₀ ℕ) : (p - q).coeff x ∈ Reach base (n + 1) := by
  rw [coeff_sub]; exact Reach.sub_mem (hp x) (hq x)

theorem coeff_mono {n n' : ℕ} {p : MvPolynomial σ K} (hp : ∀ x, p.coeff x ∈ Reach base n)
    (h : n ≤ n') (x : σ →₀ ℕ) : p.coeff x ∈ Reach base n' := Reach.mono h (hp x)

theorem coeff_leadingTerm_mem {n : ℕ} {p : MvPolynomial σ K} (hp : ∀ x, p.coeff x ∈ Reach base n)
    (x : σ →₀ ℕ) : (m.leadingTerm p).coeff x ∈ Reach base n := by
  rw [leadingTerm, coeff_monomial]
  split_ifs
  · exact hp _
  · exact Reach.zero_mem _

theorem coeff_normalize_mem {n : ℕ} {p : MvPolynomial σ K} (hp : ∀ x, p.coeff x ∈ Reach base n)
    (x : σ →₀ ℕ) : (normalize m p).coeff x ∈ Reach base (n + 1) := by
  rw [normalize, coeff_C_mul, ← div_eq_inv_mul]
  exact Reach.div_mem (hp x) (hp _)

theorem coeffIn_mk {n : ℕ} {B : List (MvPolynomial σ K)} {Q : List (ℕ × ℕ)}
    {φ : Phase (MvPolynomial σ K)} (hB : ∀ p ∈ B, ∀ x, p.coeff x ∈ Reach base n)
    (hφ : ∀ i j p r, φ = .div i j p r → (∀ x, p.coeff x ∈ Reach base n) ∧
      ∀ x, r.coeff x ∈ Reach base n) : CoeffIn base n ⟨B, Q, φ⟩ := by
  intro q hq
  cases φ with
  | idle => exact hB q (by simpa [State.polys] using hq)
  | div i j p r =>
    simp only [State.polys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl
    · exact hB q hq
    · exact (hφ i j _ r rfl).1
    · exact (hφ i j p _ rfl).2

theorem coeffIn_step {n : ℕ} {s t : State (MvPolynomial σ K)} (hs : CoeffIn base n s)
    (h : step m s = some t) : CoeffIn base (n + 3) t := by
  obtain ⟨B, Q, φ⟩ := s
  have hB : ∀ p ∈ B, ∀ x, p.coeff x ∈ Reach base n := fun p hp => hs p (List.mem_append_left _ hp)
  have hB3 : ∀ p ∈ B, ∀ x, p.coeff x ∈ Reach base (n + 3) :=
    fun p hp => coeff_mono (hB p hp) (by omega)
  have hget : ∀ k x, (B.getD k 0).coeff x ∈ Reach base n := by
    intro k x
    by_cases hk : k < B.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hB _ (List.getElem_mem hk) x
    · rw [List.getD_eq_default _ _ (by omega)]; exact Reach.zero_mem _
  cases φ with
  | idle =>
    cases Q with
    | nil => simp [step] at h
    | cons ij q =>
      obtain ⟨i, j⟩ := ij
      simp only [step, Option.some.injEq] at h
      subst h
      refine coeffIn_mk hB3 fun i' j' p r h => ?_
      simp only [Phase.div.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨fun x => coeff_mono (fun x => ?_) (show n + 2 ≤ n + 3 by omega) x,
        fun x => Reach.zero_mem _⟩
      rw [sPolynomial]
      exact coeff_sub_mem (coeff_monomial_mul_mem (hget _ _) (hget i)) 
        (coeff_monomial_mul_mem (hget _ _) (hget j)) x
  | div i j p r =>
    have hp : ∀ x, p.coeff x ∈ Reach base n := hs p (by simp [State.polys])
    have hr : ∀ x, r.coeff x ∈ Reach base n := hs r (by simp [State.polys])
    by_cases hp0 : p = 0
    · by_cases hr0 : r = 0
      · simp only [step, hp0, hr0, ite_true, Option.some.injEq] at h
        subst h
        exact coeffIn_mk hB3 fun _ _ _ _ h => by simp at h
      · simp only [step, hp0, hr0, ite_true, ite_false, Option.some.injEq] at h
        subst h
        refine coeffIn_mk (fun q hq => ?_) fun _ _ _ _ h => by simp at h
        rcases List.mem_append.1 hq with hq | hq
        · exact hB3 q hq
        · rw [List.mem_singleton.1 hq]
          exact coeff_mono (coeff_normalize_mem m hr) (by omega)
    · cases hf : B.find? fun g => decide (m.degree g ≤ m.degree p) with
      | some g =>
        have hg := hB g (List.mem_of_find?_eq_some hf)
        simp only [step, hp0, ite_false, hf, Option.some.injEq] at h
        subst h
        refine coeffIn_mk hB3 fun i' j' p' r' h => ?_
        simp only [Phase.div.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨fun x => ?_, fun x => coeff_mono hr (by omega) x⟩
        rw [reduceBy]
        refine coeff_sub_mem (fun x => coeff_mono hp (by omega) x)
          (coeff_monomial_mul_mem (Reach.div_mem (hp _) (hg _))
            (fun x => coeff_mono hg (by omega) x)) x
      | none =>
        simp only [step, hp0, ite_false, hf, Option.some.injEq] at h
        subst h
        refine coeffIn_mk hB3 fun i' j' p' r' h => ?_
        simp only [Phase.div.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨fun x => coeff_mono (coeff_sub_mem hp (coeff_leadingTerm_mem m hp)) (by omega) x,
          fun x => ?_⟩
        rw [show (r + m.leadingTerm p).coeff x = r.coeff x + (m.leadingTerm p).coeff x by simp]
        exact Reach.mono (show n + 1 ≤ n + 3 by omega)
          (Reach.add_mem (hr x) (coeff_leadingTerm_mem m hp x))

theorem coeffIn_initial (gens : List (MvPolynomial σ K)) :
    CoeffIn (coeffs gens) 1 (initial m gens) := by
  refine coeffIn_mk (fun q hq x => ?_) fun _ _ _ _ h => by simp at h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
  have hgc : ∀ x, g.coeff x ∈ Reach (coeffs gens) 0 := fun x =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨g, (List.mem_filter.1 hg).1, x, rfl⟩)
  exact coeff_normalize_mem m hgc x

/-- After `k` steps every stored coefficient uses at most `3k + 1` rounds of field operations on
the input coefficients. -/
theorem coeffIn_iterate (gens : List (MvPolynomial σ K)) (k : ℕ) :
    CoeffIn (coeffs gens) (3 * k + 1) ((advance m)^[k] (initial m gens)) := by
  induction k with
  | zero => exact coeffIn_initial m gens
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases h : step m ((advance m)^[k] (initial m gens)) with
    | none =>
      rw [advance_of_none m h]
      exact fun p hp x => Reach.mono (by omega) (ih p hp x)
    | some t =>
      simp only [advance, h, Option.getD_some]
      have := coeffIn_step m ih h
      rwa [show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring] at this

theorem coeff_eliminant_mem [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {v : σ}
    (hv : ∀ x, x ≤ v) {gens : List (MvPolynomial σ K)}
    (hJ : ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (X v) f ∈ Ideal.span {x | x ∈ gens})
    {M : ℕ} (hM : final lex gens = (advance lex)^[M] (initial lex gens)) (N : ℕ) :
    (eliminant v gens).coeff N ∈ Reach (coeffs gens) (3 * M + 1) := by
  obtain ⟨g, -, hgB, heq⟩ := eliminant_spec hv hJ
  rw [heq, coeff_uniqueAlgEquiv, ← coeff_rename_mapDomain _ (fun a b _ => Subsingleton.elim a b)]
  rw [hM] at hgB
  exact coeffIn_iterate lex gens M _ (List.mem_append_left _ hgB) _

end Arithmetic

end

end EntropyFiber.Eliminate
