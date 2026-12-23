module

public import EntropyFiber.Contracts
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bits
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace EntropyFiber

/-- Finite programs on binary stacks. Registers are named by naturals; a program mentions
finitely many. Every instruction inspects or changes one end bit of one register. -/
inductive Cmd where
  | skip
  | push (r : ℕ) (a : Bool)
  | pop (r : ℕ)
  | readBit (r : ℕ)
  | propose
  | seq (c d : Cmd)
  | branch (r : ℕ) (empty zero one : Cmd)
  | loop (r : ℕ) (body : Cmd)
  deriving DecidableEq, Countable, Repr

namespace Cmd

@[inherit_doc] infixr:60 " ;; " => Cmd.seq

abbrev Store := ℕ → List Bool

def select (l : List Bool) (e z o : Cmd) : Cmd :=
  match l with
  | [] => e
  | false :: _ => z
  | true :: _ => o

/-- `Exec c σ u n p τ`: from σ the program halts in τ after consuming exactly the fair bits u,
using n steps and p marked proposals. Divergent executions have no derivation. -/
inductive Exec : Cmd → Store → List Bool → ℕ → ℕ → Store → Prop
  | skip {σ} : Exec skip σ [] 0 0 σ
  | push {σ r a} : Exec (push r a) σ [] 1 0 (Function.update σ r (a :: σ r))
  | pop {σ r} : Exec (pop r) σ [] 1 0 (Function.update σ r (σ r).tail)
  | readBit {σ r} (a : Bool) : Exec (readBit r) σ [a] 1 0 (Function.update σ r (a :: σ r))
  | propose {σ} : Exec propose σ [] 1 1 σ
  | seq {c d σ τ ρ u v n m p q} : Exec c σ u n p τ → Exec d τ v m q ρ →
      Exec (c ;; d) σ (u ++ v) (n + m) (p + q) ρ
  | branch {r e z o σ τ u n p} : Exec (select (σ r) e z o) σ u n p τ →
      Exec (branch r e z o) σ u (n + 1) p τ
  | done {r c σ} : σ r = [] → Exec (loop r c) σ [] 1 0 σ
  | again {r c σ τ ρ u v n m p q} : σ r ≠ [] → Exec c σ u n p τ → Exec (loop r c) τ v m q ρ →
      Exec (loop r c) σ (u ++ v) (n + m + 1) (p + q) ρ

namespace Exec
variable {c d : Cmd} {σ τ ρ : Store} {u v : List Bool} {n m p q r : ℕ}

/-- Determinism on a common bit stream. It also says that halting transcripts are prefix-free. -/
theorem unique (h : Exec c σ u n p τ) : ∀ {u' n' p' τ'}, Exec c σ u' n' p' τ' →
    ∀ {w w'}, u ++ w = u' ++ w' → u = u' ∧ n = n' ∧ p = p' ∧ τ = τ' := by
  induction h with
  | skip => intro _ _ _ _ h' _ _ _; cases h'; simp
  | push => intro _ _ _ _ h' _ _ _; cases h'; simp
  | pop => intro _ _ _ _ h' _ _ _; cases h'; simp
  | readBit a =>
    intro _ _ _ _ h' _ _ e
    cases h'
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    simp [e.1]
  | propose => intro _ _ _ _ h' _ _ _; cases h'; simp
  | seq _ _ ih₁ ih₂ =>
    intro _ _ _ _ h' _ _ e
    cases h' with
    | seq a b =>
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih₁ a e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih₂ b (List.append_cancel_left e)
      simp
  | branch _ ih =>
    intro _ _ _ _ h' _ _ e
    cases h' with
    | branch a =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih a e
      simp
  | done h =>
    intro _ _ _ _ h' _ _ _
    cases h' with
    | done => simp
    | again h' => exact absurd h h'
  | again h _ _ ih₁ ih₂ =>
    intro _ _ _ _ h' _ _ e
    cases h' with
    | done h' => exact absurd h' h
    | again _ a b =>
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih₁ a e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih₂ b (List.append_cancel_left e)
      simp

/-- Reading is charged. -/
theorem bits_le (h : Exec c σ u n p τ) : u.length ≤ n := by
  induction h <;> (try simp) <;> omega

theorem proposals_le (h : Exec c σ u n p τ) : p ≤ n := by
  induction h <;> omega

/-- Writing is charged. -/
theorem length_le (h : Exec c σ u n p τ) (r : ℕ) : (τ r).length ≤ (σ r).length + n := by
  induction h with
  | skip | propose | done => omega
  | @push σ s a | @readBit σ s a =>
    by_cases e : r = s
    · subst e; simp
    · simp [Function.update_of_ne e]
  | @pop σ s =>
    by_cases e : r = s
    · subst e; simp; omega
    · simp [Function.update_of_ne e]
  | seq | branch | again => omega

theorem seq_iff : Exec (c ;; d) σ u n p ρ ↔ ∃ u₁ u₂ n₁ n₂ p₁ p₂ τ,
    Exec c σ u₁ n₁ p₁ τ ∧ Exec d τ u₂ n₂ p₂ ρ ∧ u = u₁ ++ u₂ ∧ n = n₁ + n₂ ∧ p = p₁ + p₂ := by
  constructor
  · rintro ⟨⟩
    exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, _, _, _, _, a, b, rfl, rfl, rfl⟩
    exact .seq a b

theorem branch_iff {e z o : Cmd} : Exec (Cmd.branch r e z o) σ u n p τ ↔
    ∃ k, n = k + 1 ∧ Exec (select (σ r) e z o) σ u k p τ := by
  constructor
  · rintro ⟨⟩
    exact ⟨_, rfl, ‹_›⟩
  · rintro ⟨_, rfl, h⟩
    exact .branch h

/-- After a preparation without random bits, only the suffix program determines the transcript. -/
theorem after_prep (h : Exec c σ [] m q τ) : Exec (c ;; d) σ u n p ρ ↔
    ∃ k l, n = m + k ∧ p = q + l ∧ Exec d τ u k l ρ := by
  constructor
  · rintro ⟨⟩
    rename_i a b
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h.unique a (w := _ ) (w' := []) (by simp; rfl)
    exact ⟨_, _, rfl, rfl, b⟩
  · rintro ⟨_, _, rfl, rfl, b⟩
    exact .seq h b

end Exec

/-! ### Iterations, including those with random costs -/

structure Trial where
  bits : List Bool
  steps : ℕ
  proposals : ℕ

/-- The successive executions of a loop body, stopping when the guard is empty. -/
inductive Trials (r : ℕ) (c : Cmd) : Store → List Trial → Store → Prop
  | nil {σ} : σ r = [] → Trials r c σ [] σ
  | cons {σ τ ρ t l} : σ r ≠ [] → Exec c σ t.bits t.steps t.proposals τ → Trials r c τ l ρ →
      Trials r c σ (t :: l) ρ

/-- Exact accounting. Failed and successful iterations all contribute. -/
theorem Exec.loop_iff {r : ℕ} {c : Cmd} {σ τ : Store} {u : List Bool} {n p : ℕ} :
    Exec (loop r c) σ u n p τ ↔ ∃ l, Trials r c σ l τ ∧ u = (l.map Trial.bits).flatten ∧
      n = (l.map Trial.steps).sum + l.length + 1 ∧ p = (l.map Trial.proposals).sum := by
  constructor
  · intro h
    generalize e : loop r c = a at h
    induction h with
    | done h => cases e; exact ⟨[], .nil h, by simp⟩
    | @again _ _ _ _ _ u v n m p q h a _ _ ih =>
      cases e
      obtain ⟨l, hl, rfl, rfl, rfl⟩ := ih rfl
      refine ⟨⟨u, n, p⟩ :: l, .cons h a hl, by simp, ?_, by simp⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    | _ => cases e
  · rintro ⟨l, h, rfl, rfl, rfl⟩
    induction h with
    | nil h => exact .done h
    | @cons _ _ _ t l h a _ ih =>
      have := Exec.again h a ih
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons]
      convert this using 1
      omega

/-! ### Locality and relocation of subroutines -/

def regs : Cmd → Finset ℕ
  | skip | propose => ∅
  | push r _ | pop r | readBit r => {r}
  | seq c d => c.regs ∪ d.regs
  | branch r e z o => {r} ∪ (e.regs ∪ (z.regs ∪ o.regs))
  | loop r c => {r} ∪ c.regs

theorem select_regs (l : List Bool) (e z o : Cmd) :
    (select l e z o).regs ⊆ e.regs ∪ (z.regs ∪ o.regs) := by
  intro x hx
  unfold select at hx
  split at hx <;> simp [hx]

theorem Exec.frame {c : Cmd} {σ τ : Store} {u : List Bool} {n p : ℕ} (h : Exec c σ u n p τ) :
    ∀ r ∉ c.regs, τ r = σ r := by
  induction h with
  | skip | propose | done => intros; rfl
  | push | pop | readBit _ =>
    intro r hr
    exact Function.update_of_ne (by simpa [regs] using hr) _ _
  | seq _ _ ih₁ ih₂ =>
    intro r hr
    simp only [regs, Finset.mem_union, not_or] at hr
    rw [ih₂ r hr.2, ih₁ r hr.1]
  | branch _ ih =>
    intro r hr
    refine ih r fun h => hr ?_
    exact Finset.mem_union_right _ (select_regs _ _ _ _ h)
  | again _ _ _ ih₁ ih₂ =>
    intro r hr
    rw [ih₂ r hr, ih₁ r fun h => hr (Finset.mem_union_right _ h)]

def rename (f : ℕ → ℕ) : Cmd → Cmd
  | skip => skip
  | push r a => push (f r) a
  | pop r => pop (f r)
  | readBit r => readBit (f r)
  | propose => propose
  | seq c d => seq (c.rename f) (d.rename f)
  | branch r e z o => branch (f r) (e.rename f) (z.rename f) (o.rename f)
  | loop r c => loop (f r) (c.rename f)

theorem select_rename (f : ℕ → ℕ) (l : List Bool) (e z o : Cmd) :
    select l (e.rename f) (z.rename f) (o.rename f) = (select l e z o).rename f := by
  unfold select
  split <;> rfl

/-- Write a small store into the registers named by f and keep every other register. -/
noncomputable def graft (f : ℕ → ℕ) (σ τ : Store) : Store := Function.extend f σ τ

section Graft
variable {f : ℕ → ℕ} (hf : Function.Injective f)
include hf

theorem graft_apply (σ τ : Store) (r : ℕ) : graft f σ τ (f r) = σ r := hf.extend_apply ..

theorem graft_update (σ τ : Store) (r : ℕ) (l : List Bool) :
    graft f (Function.update σ r l) τ = Function.update (graft f σ τ) (f r) l := by
  funext x
  by_cases h : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := h
    rw [graft_apply hf]
    by_cases e : y = r
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne (hf.ne e), graft_apply hf]
  · rw [Function.update_of_ne (fun e => h ⟨r, e.symm⟩)]
    simp only [graft, Function.extend_apply' _ _ _ h]

/-- A subroutine runs on relocated registers with identical transcript and costs. -/
theorem Exec.rename {c : Cmd} {σ τ : Store} {u : List Bool} {n p : ℕ} (h : Exec c σ u n p τ)
    (κ : Store) : Exec (c.rename f) (graft f σ κ) u n p (graft f τ κ) := by
  induction h with
  | skip => exact .skip
  | @push σ r a =>
    rw [graft_update hf, ← graft_apply hf σ κ r]
    exact .push
  | @pop σ r =>
    rw [graft_update hf, ← graft_apply hf σ κ r]
    exact .pop
  | @readBit σ r a =>
    rw [graft_update hf, ← graft_apply hf σ κ r]
    exact .readBit a
  | propose => exact .propose
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | @branch r e z o σ _ _ _ _ _ ih =>
    refine .branch ?_
    rw [graft_apply hf, select_rename]
    exact ih
  | done h => exact .done (by rwa [graft_apply hf])
  | again h _ _ ih₁ ih₂ => exact .again (by rwa [graft_apply hf]) ih₁ ih₂

/-- Relocation introduces no further halting transcripts, also for programs reading random bits. -/
theorem Exec.of_rename {a : Cmd} {ς ς' : Store} {u : List Bool} {n p : ℕ}
    (h : Exec a ς u n p ς') (κ : Store) : ∀ (c : Cmd) (σ : Store), a = c.rename f →
      ς = graft f σ κ → ∃ τ, Exec c σ u n p τ ∧ ς' = graft f τ κ := by
  induction h with
  | skip =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq] at e
    exact ⟨σ, .skip, rfl⟩
  | push =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.push.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, .push, by rw [graft_update hf, graft_apply hf]⟩
  | pop =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.pop.injEq] at e
    subst e
    exact ⟨_, .pop, by rw [graft_update hf, graft_apply hf]⟩
  | readBit x =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.readBit.injEq] at e
    subst e
    exact ⟨_, .readBit x, by rw [graft_update hf, graft_apply hf]⟩
  | propose =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq] at e
    exact ⟨σ, .propose, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.seq.injEq] at e
    obtain ⟨τ, h₁, rfl⟩ := ih₁ _ σ e.1 rfl
    obtain ⟨ρ, h₂, rfl⟩ := ih₂ _ τ e.2 rfl
    exact ⟨ρ, .seq h₁ h₂, rfl⟩
  | branch _ ih =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.branch.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨τ, h, rfl⟩ := ih _ σ (by rw [graft_apply hf, select_rename]) rfl
    exact ⟨τ, .branch h, rfl⟩
  | done h =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.loop.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [graft_apply hf] at h
    exact ⟨σ, .done h, rfl⟩
  | again h _ _ ih₁ ih₂ =>
    rintro c σ e rfl
    cases c <;> simp only [Cmd.rename, reduceCtorEq, Cmd.loop.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [graft_apply hf] at h
    obtain ⟨τ, h₁, rfl⟩ := ih₁ _ σ rfl rfl
    obtain ⟨ρ, h₂, rfl⟩ := ih₂ (Cmd.loop _ _) τ rfl rfl
    exact ⟨ρ, .again h h₁ h₂, rfl⟩

theorem Exec.rename_iff {c : Cmd} {σ κ ς : Store} {u : List Bool} {n p : ℕ} :
    Exec (c.rename f) (graft f σ κ) u n p ς ↔ ∃ τ, Exec c σ u n p τ ∧ ς = graft f τ κ :=
  ⟨fun h => h.of_rename hf κ c σ rfl rfl, fun ⟨_, h, e⟩ => e ▸ h.rename hf κ⟩

end Graft

/-! ### Deterministic executions with a time bound -/

def Runs (c : Cmd) (σ : Store) (T : ℕ) (τ : Store) : Prop := ∃ n ≤ T, Exec c σ [] n 0 τ

namespace Runs
variable {c d : Cmd} {σ τ ρ : Store} {S T r : ℕ}

theorem mono (h : Runs c σ S τ) (le : S ≤ T) : Runs c σ T τ := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn.trans le, h⟩

theorem congr (h : Runs c σ T τ) (e : τ = ρ) : Runs c σ T ρ := e ▸ h

theorem skip : Runs Cmd.skip σ 0 σ := ⟨0, le_rfl, .skip⟩

theorem push {a : Bool} : Runs (Cmd.push r a) σ 1 (Function.update σ r (a :: σ r)) :=
  ⟨1, le_rfl, .push⟩

theorem pop : Runs (Cmd.pop r) σ 1 (Function.update σ r (σ r).tail) := ⟨1, le_rfl, .pop⟩

theorem seq (h : Runs c σ S τ) (h' : Runs d τ T ρ) : Runs (c ;; d) σ (S + T) ρ := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, hm, h'⟩ := h'
  exact ⟨n + m, by omega, .seq h h'⟩

theorem branch {e z o : Cmd} (h : Runs (select (σ r) e z o) σ T τ) :
    Runs (Cmd.branch r e z o) σ (T + 1) τ := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n + 1, by omega, .branch h⟩

theorem done (h : σ r = []) : Runs (Cmd.loop r c) σ 1 σ := ⟨1, le_rfl, .done h⟩

theorem again (h : σ r ≠ []) (a : Runs c σ S τ) (b : Runs (Cmd.loop r c) τ T ρ) :
    Runs (Cmd.loop r c) σ (S + T + 1) ρ := by
  obtain ⟨n, hn, a⟩ := a
  obtain ⟨m, hm, b⟩ := b
  exact ⟨n + m + 1, by omega, .again h a b⟩

/-- A loop with K iterations costs the sum of its bodies, K+1 guard tests. -/
theorem loop {K : ℕ} : ∀ {s : ℕ → Store} {T : ℕ → ℕ}, (∀ i < K, s i r ≠ []) → s K r = [] →
    (∀ i < K, Runs c (s i) (T i) (s (i + 1))) →
    Runs (Cmd.loop r c) (s 0) (∑ i ∈ Finset.range K, T i + K + 1) (s K) := by
  induction K with
  | zero => intro s T _ h _; simpa using done h
  | succ K ih =>
    intro s T h h' a
    refine (again (h 0 (by omega)) (a 0 (by omega)) (ih (s := fun i => s (i + 1))
      (T := fun i => T (i + 1)) (fun i hi => h _ (by omega)) h'
      (fun i hi => a _ (by omega)))).mono ?_
    rw [Finset.sum_range_succ']
    omega

theorem loop_uniform {K : ℕ} {s : ℕ → Store} (h : ∀ i < K, s i r ≠ []) (h' : s K r = [])
    (a : ∀ i < K, Runs c (s i) T (s (i + 1))) :
    Runs (Cmd.loop r c) (s 0) (K * (T + 1) + 1) (s K) :=
  (loop h h' a).mono (by simp [Nat.mul_add])

theorem rename {f : ℕ → ℕ} (hf : Function.Injective f) (h : Runs c σ T τ) (κ : Store) :
    Runs (c.rename f) (graft f σ κ) T (graft f τ κ) := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, h.rename hf κ⟩

theorem unique (h : Runs c σ S τ) (h' : Runs c σ T ρ) : τ = ρ := by
  obtain ⟨n, _, h⟩ := h
  obtain ⟨m, _, h'⟩ := h'
  exact (h.unique h' (w := []) (w' := []) rfl).2.2.2

theorem length_le (h : Runs c σ T τ) (r : ℕ) : (τ r).length ≤ (σ r).length + T := by
  obtain ⟨n, hn, h⟩ := h
  exact (h.length_le r).trans (by omega)

end Runs
end Cmd
/-! ## Binary input and output -/

def natBits (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

def value (l : List Bool) : ℕ := l.foldr Nat.bit 0

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, value, List.foldr_cons, ← value, ih]

@[simp] theorem value_natBits (n : ℕ) : value (natBits n) = n := by
  unfold natBits
  split
  · next h => subst h; rfl
  · exact value_bits n

theorem length_natBits (n : ℕ) : (natBits n).length = max 1 n.size := by
  unfold natBits
  split
  · next h => subst h; simp
  · next h =>
    rw [Nat.size_eq_bits_len, max_eq_right]
    exact Nat.size_pos.mpr (Nat.pos_of_ne_zero h)

/-- Sign first, then binary digits from the least significant one. Zero has one digit. -/
def intBits (z : ℤ) : List Bool := decide (z < 0) :: natBits z.natAbs

theorem intBits_injective : Function.Injective intBits := by
  intro x y h
  simp only [intBits, List.cons.injEq, decide_eq_decide] at h
  have := congrArg value h.2
  simp only [value_natBits] at this
  omega

theorem length_intBits (z : ℤ) : (intBits z).length = 1 + max 1 z.natAbs.size := by
  simp [intBits, length_natBits, add_comm]

/-- A self-delimiting binary representation. -/
structure Code (α : Type) where
  enc : α → List Bool
  prefix_free : ∀ {x y u v}, enc x ++ u = enc y ++ v → x = y ∧ u = v

namespace Code

theorem injective {α : Type} (E : Code α) : Function.Injective E.enc := fun x y h =>
  (E.prefix_free (u := []) (v := []) (by rw [h])).1

/-- Each digit follows a continuation bit true. The final false is part of the output. -/
def wrap : List Bool → List Bool
  | [] => [false]
  | a :: l => true :: a :: wrap l

theorem length_wrap (l : List Bool) : (wrap l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [wrap, List.length_cons, ih]; omega

theorem wrap_prefix : ∀ {l k u v : List Bool}, wrap l ++ u = wrap k ++ v → l = k ∧ u = v
  | [], [], _, _, h => ⟨rfl, by simpa [wrap] using h⟩
  | [], _ :: _, _, _, h => by simp [wrap] at h
  | _ :: _, [], _, _, h => by simp [wrap] at h
  | a :: l, b :: k, u, v, h => by
    simp only [wrap, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := wrap_prefix h.2
    exact ⟨by rw [h.1], rfl⟩

def nat : Code ℕ where
  enc n := wrap (natBits n)
  prefix_free h := by
    obtain ⟨h, h'⟩ := wrap_prefix h
    exact ⟨by simpa using congrArg value h, h'⟩

def pointBits : (d : ℕ) → Point d → List Bool
  | 0, _ => []
  | d + 1, x => nat.enc (x 0) ++ pointBits d (fun i => x i.succ)

theorem point_prefix : ∀ {d : ℕ} {x y : Point d} {u v : List Bool},
    pointBits d x ++ u = pointBits d y ++ v → x = y ∧ u = v
  | 0, _, _, _, _, h => ⟨Subsingleton.elim _ _, h⟩
  | d + 1, x, y, u, v, h => by
    simp only [pointBits, List.append_assoc] at h
    obtain ⟨h₀, h⟩ := nat.prefix_free h
    obtain ⟨h₁, rfl⟩ := point_prefix h
    refine ⟨funext fun i => ?_, rfl⟩
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact congrFun h₁ i

/-- Fixed dimension, with coordinates in increasing order. -/
def point (d : ℕ) : Code (Point d) := ⟨pointBits d, point_prefix⟩

theorem length_point : ∀ {d : ℕ} (x : Point d),
    ((point d).enc x).length = ∑ i, (2 * max 1 (x i).size + 1)
  | 0, _ => rfl
  | d + 1, x => by
    have := length_point fun i => x i.succ
    simp only [point] at this
    simp only [point, pointBits, List.length_append, this, Fin.sum_univ_succ]
    simp [nat, length_wrap, length_natBits]

/-- The empty symbol is the halted output `[false]`. A tape in another format has no output. -/
def option {α : Type} (E : Code α) : Code (Option α) where
  enc
    | none => [false]
    | some x => true :: E.enc x
  prefix_free {x y _ _} h := by
    cases x <;> cases y <;> simp only [List.cons_append, List.nil_append, List.cons.injEq,
      Bool.true_eq_false, Bool.false_eq_true, false_and, true_and] at h
    · exact ⟨rfl, h⟩
    · obtain ⟨rfl, rfl⟩ := E.prefix_free h
      exact ⟨rfl, rfl⟩

def listBits {α : Type} (E : Code α) : List α → List Bool
  | [] => [false]
  | x :: l => true :: (E.enc x ++ listBits E l)

theorem list_prefix {α : Type} {E : Code α} : ∀ {l k : List α} {u v : List Bool},
    listBits E l ++ u = listBits E k ++ v → l = k ∧ u = v
  | [], [], _, _, h => ⟨rfl, by simpa [listBits] using h⟩
  | [], _ :: _, _, _, h => by simp [listBits] at h
  | _ :: _, [], _, _, h => by simp [listBits] at h
  | x :: l, y :: k, u, v, h => by
    simp only [listBits, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := E.prefix_free h
    obtain ⟨rfl, rfl⟩ := list_prefix h'
    exact ⟨rfl, rfl⟩

def list {α : Type} (E : Code α) : Code (List α) := ⟨listBits E, list_prefix⟩

theorem length_list {α : Type} (E : Code α) (l : List α) :
    ((list E).enc l).length = (l.map fun x => (E.enc x).length + 1).sum + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [list] at ih
    simp only [list, listBits, List.length_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    omega

end Code

section IO
variable {s m : ℕ}

/-- Register 0 is the output. Registers 1 to s hold the signed right-hand side. -/
def load (b : RHS s) : Cmd.Store
  | 0 => []
  | r + 1 => if h : r < s then intBits (b ⟨r, h⟩) else []

@[simp] theorem load_zero (b : RHS s) : load b 0 = [] := rfl

@[simp] theorem load_succ (b : RHS s) (i : Fin s) : load b (i + 1) = intBits (b i) := by
  simp [load]

theorem load_beyond (b : RHS s) {r : ℕ} (h : s < r) : load b r = [] := by
  cases r with
  | zero => rfl
  | succ r => exact dite_eq_right (by omega)

/-- L is literally the number of bits written on the input registers. -/
theorem length_load (b : RHS s) : ∑ i : Fin s, (load b (i + 1)).length = inputLength b := by
  simp [length_intBits, inputLength]

theorem load_injective : Function.Injective (load (s := s)) := fun b c h =>
  funext fun i => intBits_injective (by simpa using congrFun h (i + 1))

theorem Model.two_le_inputLength (M : Model s m) (b : RHS s) : 2 ≤ inputLength b :=
  calc 2 ≤ 1 + max 1 (b M.total).natAbs.size := by omega
    _ ≤ _ := Finset.single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ M.total)

/-- Writing any point of the fiber is linear in the input length for a fixed model. -/
theorem Model.length_output (M : Model s m) (b : RHS s) {x : Point m} (hx : M.feasible b x) :
    ((Code.point m).option.enc (some x)).length ≤ 1 + m * (2 * inputLength b + 1) := by
  have cell : ∀ i, 2 * max 1 (x i).size + 1 ≤ 2 * inputLength b + 1 := by
    intro i
    have h₁ : (x i).size ≤ (b M.total).natAbs.size := Nat.size_le_size (by
      have := M.cell_le b hx i
      unfold N at this
      omega)
    have h₂ : 1 + max 1 (b M.total).natAbs.size ≤ inputLength b :=
      Finset.single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ M.total)
    omega
  have : ((Code.point m).option.enc (some x)).length = ((Code.point m).enc x).length + 1 := rfl
  rw [this, Code.length_point]
  have := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => cell i
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

end IO

/-! ## Connection to the public execution record -/

namespace Cmd
variable {α : Type} {c d : Cmd} {σ τ : Store} {E : Code α} {u : List Bool}

open Classical in
/-- The transcript u is a leaf exactly when the program halts after consuming all of u and
register 0 contains a complete encoded output. -/
noncomputable def toRun (c : Cmd) (σ : Store) (E : Code α) : Run α where
  leaf u := if h : ∃ (t : Trace α) (τ : Store),
      Exec c σ u t.steps t.proposals τ ∧ τ 0 = E.enc t.output then some h.choose else none
  terminal := by
    intro u t h v hv
    split at h
    · next h₁ =>
      refine dite_eq_right ?_
      rintro ⟨t', τ', h₂, -⟩
      obtain ⟨τ, h₁, -⟩ := h₁.choose_spec
      have := (h₁.unique h₂ (w := v) (w' := []) (by simp)).1
      exact hv (by simpa using this)
    · cases h

theorem leaf_iff {t : Trace α} : (toRun c σ E).leaf u = some t ↔
    ∃ τ, Exec c σ u t.steps t.proposals τ ∧ τ 0 = E.enc t.output := by
  constructor
  · intro h
    simp only [toRun] at h
    split at h
    · next h₁ => cases h; exact h₁.choose_spec
    · cases h
  · intro h
    have h₁ : ∃ (t : Trace α) (τ : Store),
      Exec c σ u t.steps t.proposals τ ∧ τ 0 = E.enc t.output := ⟨t, h⟩
    simp only [toRun, dite_eq_left h₁, Option.some.injEq]
    obtain ⟨τ, h, o⟩ := h
    obtain ⟨ρ, h', o'⟩ := h₁.choose_spec
    obtain ⟨-, hn, hp, rfl⟩ := h'.unique h (w := []) (w' := []) rfl
    have := E.injective (o'.symm.trans o)
    generalize h₁.choose = t' at *
    cases t; cases t'
    simp_all

/-- A deterministic execution is the leaf at the empty transcript. -/
theorem Runs.leaf {T : ℕ} (h : Runs c σ T τ) {x : α} (hx : τ 0 = E.enc x) :
    ∃ n ≤ T, (toRun c σ E).leaf [] = some ⟨x, n, 0⟩ := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, leaf_iff.mpr ⟨τ, h, hx⟩⟩

/-- Preparation is charged on every leaf and leaves the transcripts unchanged. -/
theorem leaf_after_prep {k q : ℕ} (h : Exec c σ [] k q τ) (u : List Bool) :
    (toRun (c ;; d) σ E).leaf u =
      ((toRun d τ E).leaf u).map fun t => ⟨t.output, k + t.steps, q + t.proposals⟩ := by
  ext t
  rw [Option.map_eq_some_iff, leaf_iff]
  constructor
  · rintro ⟨ρ, h', o⟩
    obtain ⟨n, p, hn, hp, h'⟩ := h.after_prep.mp h'
    exact ⟨⟨t.output, n, p⟩, leaf_iff.mpr ⟨ρ, h', o⟩, by cases t; simp_all⟩
  · rintro ⟨t', h', rfl⟩
    obtain ⟨ρ, h', o⟩ := leaf_iff.mp h'
    exact ⟨ρ, .seq h h', o⟩

/-- Reading the consumed bits is part of the time on every leaf. -/
theorem leaf_costs {t : Trace α} (h : (toRun c σ E).leaf u = some t) :
    u.length ≤ t.steps ∧ t.proposals ≤ t.steps ∧
      (E.enc t.output).length ≤ (σ 0).length + t.steps := by
  obtain ⟨τ, h, o⟩ := leaf_iff.mp h
  exact ⟨h.bits_le, h.proposals_le, o ▸ h.length_le 0⟩

end Cmd

/-- With no random bits there is one leaf, so every mean is its value. -/
theorem Run.mean_of_nil {α : Type} {r : Run α} {t : Trace α} (h : r.leaf [] = some t)
    (f : List Bool → Trace α → ℝ) : r.mean f (f [] t) := by
  have e : ∀ u ≠ [], r.leaf u = none := fun u hu => r.terminal [] t h u hu
  have := hasSum_single (f := fun u => match r.leaf u with
    | none => (0 : ℝ)
    | some t => f u t / 2 ^ u.length) [] (fun u hu => by simp only [e u hu])
  simp only [h, List.length_nil, pow_zero, div_one] at this
  exact this

/-- Expected time after a deterministic preparation, when the remaining program halts surely. -/
theorem Cmd.mean_after_prep {α : Type} {c d : Cmd} {σ τ : Cmd.Store} {E : Code α} {k q : ℕ}
    (h : Cmd.Exec c σ [] k q τ) {T : ℝ} (one : (Cmd.toRun d τ E).mean (fun _ _ => 1) 1)
    (time : (Cmd.toRun d τ E).mean (fun _ t => t.steps) T) :
    (Cmd.toRun (c ;; d) σ E).mean (fun _ t => t.steps) (k + T) := by
  have := (one.mul_left (k : ℝ)).add time
  rw [mul_one] at this
  refine this.congr_fun ?_
  intro u
  simp only [Cmd.leaf_after_prep h u]
  cases (Cmd.toRun d τ E).leaf u with
  | none => simp
  | some t => simp; ring

/-- The concrete machine to be used in the final theorems. Programs are fixed before the input b;
their type is countable, so no program can carry a real number or an oracle. -/
noncomputable def bitMachine (s m : ℕ) : Machine s m where
  Sampler := Cmd
  Enumerator := Cmd
  sample c b := c.toRun (load b) (Code.point m).option
  enumerate c b := c.toRun (load b) (Code.point m).list

instance (s m : ℕ) : Countable (bitMachine s m).Sampler := inferInstanceAs (Countable Cmd)
instance (s m : ℕ) : Countable (bitMachine s m).Enumerator := inferInstanceAs (Countable Cmd)

/-! ## Linear passes over a register -/

namespace Cmd

def clear (a : ℕ) : Cmd := loop a (pop a)

/-- Move a onto b, reversing the order. -/
def drain (a b : ℕ) : Cmd :=
  loop a (branch a skip (pop a ;; push b false) (pop a ;; push b true))

/-- Duplicate a onto b through an empty scratch register t. -/
def copy (a b t : ℕ) : Cmd :=
  drain a t ;; loop t (branch t skip (pop t ;; push a false ;; push b false)
    (pop t ;; push a true ;; push b true))

theorem clear_runs (a : ℕ) (σ : Store) :
    Runs (clear a) σ (2 * (σ a).length + 1) (Function.update σ a []) := by
  generalize h : σ a = l
  induction l generalizing σ with
  | nil => rw [← h, Function.update_eq_self]; exact (Runs.done h).mono (by omega)
  | cons x l ih =>
    have := ih (Function.update σ a l) (by simp)
    rw [Function.update_idem] at this
    refine (Runs.again (by simp [h]) Runs.pop (T := 2 * l.length + 1)
      (by rw [h]; exact this)).mono ?_
    simp only [List.length_cons]; omega

theorem drain_runs {a b : ℕ} (ab : a ≠ b) (σ : Store) :
    Runs (drain a b) σ (4 * (σ a).length + 1)
      (Function.update (Function.update σ a []) b ((σ a).reverse ++ σ b)) := by
  generalize h : σ a = l
  induction l generalizing σ with
  | nil =>
    have : Function.update (Function.update σ a []) b ([].reverse ++ σ b) = σ := by
      rw [← h, Function.update_eq_self]; simp [h]
    rw [this]; exact (Runs.done h).mono (by omega)
  | cons x l ih =>
    have body : Runs (branch a skip (pop a ;; push b false) (pop a ;; push b true)) σ 3
        (Function.update (Function.update σ a l) b (x :: σ b)) := by
      refine Runs.branch (T := 2) ?_
      have := (Runs.pop (σ := σ) (r := a)).seq (Runs.push (r := b) (a := x))
      rw [h, List.tail_cons, Function.update_of_ne ab.symm] at this
      cases x <;> simpa [select, h] using this
    have := ih (Function.update (Function.update σ a l) b (x :: σ b))
      (by simp [Function.update_of_ne ab])
    refine (Runs.again (by simp [h]) body (T := 4 * l.length + 1) (this.congr ?_)).mono ?_
    · funext r
      by_cases hb : r = b
      · subst hb; simp
      · by_cases ha : r = a
        · subst ha; simp [hb]
        · simp [ha, hb]
    · simp only [List.length_cons]; omega

theorem copy_runs {a b t : ℕ} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (σ : Store) (ht : σ t = []) :
    Runs (copy a b t) σ (9 * (σ a).length + 2) (Function.update σ b (σ a ++ σ b)) := by
  have back : ∀ (l : List Bool) (ρ : Store), ρ t = l →
      Runs (loop t (branch t skip (pop t ;; push a false ;; push b false)
        (pop t ;; push a true ;; push b true))) ρ (5 * l.length + 1)
        (Function.update (Function.update (Function.update ρ t []) a (l.reverse ++ ρ a)) b
          (l.reverse ++ ρ b)) := by
    intro l
    induction l with
    | nil =>
      intro ρ h
      have : Function.update (Function.update (Function.update ρ t []) a ([].reverse ++ ρ a)) b
          ([].reverse ++ ρ b) = ρ := by
        rw [← h, Function.update_eq_self]; simp [h]
      rw [this]; exact (Runs.done h).mono (by omega)
    | cons x l ih =>
      intro ρ h
      have body : Runs (branch t skip (pop t ;; push a false ;; push b false)
          (pop t ;; push a true ;; push b true)) ρ 4
          (Function.update (Function.update (Function.update ρ t l) a (x :: ρ a)) b (x :: ρ b)) := by
        refine Runs.branch (T := 3) ?_
        have := (Runs.pop (σ := ρ) (r := t)).seq
          ((Runs.push (r := a) (a := x)).seq (Runs.push (r := b) (a := x)))
        rw [h, List.tail_cons, Function.update_of_ne ab.symm, Function.update_of_ne bt,
          Function.update_of_ne at'] at this
        cases x <;> simpa [select, h] using this
      have := ih (Function.update (Function.update (Function.update ρ t l) a (x :: ρ a)) b (x :: ρ b))
        (by simp [Function.update_of_ne at'.symm, Function.update_of_ne bt.symm])
      refine (Runs.again (by simp [h]) body (T := 5 * l.length + 1) (this.congr ?_)).mono ?_
      · funext r
        by_cases hb : r = b
        · subst hb; simp
        · by_cases ha : r = a
          · subst ha; simp [hb]
          · by_cases hr : r = t
            · subst hr; simp [ha, hb]
            · simp [ha, hb, hr]
      · simp only [List.length_cons]; omega
  have h := (drain_runs at' σ).seq (back (σ a).reverse _ (by simp [ht]))
  refine (h.mono (T := 9 * (σ a).length + 2) (by simp; omega)).congr ?_
  funext r
  by_cases hb : r = b
  · subst hb; simp [ab.symm, bt]
  · by_cases ha : r = a
    · subst ha; simp [hb, at']
    · by_cases hr : r = t
      · subst hr; simp [ha, hb, ht]
      · simp [ha, hb, hr]

end Cmd

/-! ## Quasilinear costs with a polynomial precision parameter -/

theorem one_le_log {n : ℕ} (h : 1 ≤ n) : 1 ≤ Real.log (2 + n) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (1 : ℝ) ≤ n := by exact_mod_cast h
  linarith [Real.exp_one_lt_d9]

namespace Budget

theorem soft_nonneg (B : Budget) (n : ℕ) : 0 ≤ B.soft n := by
  have := B.positive
  have : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  unfold soft
  positivity

theorem soft_mono (B : Budget) {n k : ℕ} (h : n ≤ k) : B.soft n ≤ B.soft k := by
  have := B.positive
  have h' : (n : ℝ) ≤ k := by exact_mod_cast h
  have : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have : Real.log (2 + n) ≤ Real.log (2 + k) := Real.log_le_log (by positivity) (by linarith)
  unfold soft
  gcongr

/-- One budget dominating two others at every length. -/
def join (B D : Budget) : Budget where
  factor := B.factor + D.factor
  positive := add_pos B.positive D.positive
  degree := max B.degree D.degree

theorem soft_add_le (B D : Budget) (n : ℕ) : B.soft n + D.soft n ≤ (B.join D).soft n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [soft]
  have hB := B.positive
  have hD := D.positive
  have hl := one_le_log h
  have h₁ := pow_le_pow_right₀ hl (le_max_left B.degree D.degree)
  have h₂ := pow_le_pow_right₀ hl (le_max_right B.degree D.degree)
  calc B.soft n + D.soft n
      ≤ B.factor * n * Real.log (2 + n) ^ max B.degree D.degree +
        D.factor * n * Real.log (2 + n) ^ max B.degree D.degree := by unfold soft; gcongr
    _ = (B.join D).soft n := by unfold soft join; ring

theorem soft_le_join_left (B D : Budget) (n : ℕ) : B.soft n ≤ (B.join D).soft n :=
  (le_add_of_nonneg_right (D.soft_nonneg n)).trans (B.soft_add_le D n)

theorem soft_le_join_right (B D : Budget) (n : ℕ) : D.soft n ≤ (B.join D).soft n :=
  (le_add_of_nonneg_left (B.soft_nonneg n)).trans (B.soft_add_le D n)

def scale (B : Budget) (c : ℝ) (h : 0 < c) : Budget := ⟨c * B.factor, mul_pos h B.positive, B.degree⟩

theorem soft_scale (B : Budget) (c : ℝ) (h : 0 < c) (n : ℕ) : (B.scale c h).soft n = c * B.soft n := by
  unfold soft scale; ring

def unit : Budget := ⟨1, one_pos, 0⟩

@[simp] theorem soft_unit (n : ℕ) : unit.soft n = n := by simp [soft, unit]

/-- Section 14.8: the precision separates from the input length with the same factor and degree. -/
theorem soft_split (B : Budget) {L : ℕ} (h : 1 ≤ L) (v : ℕ) :
    B.soft (L + v) ≤ B.soft L * (1 + v) ^ (B.degree + 1) := by
  have hB := B.positive
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast h
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hl := one_le_log h
  have hn : 0 ≤ Real.log (2 + ((L + v : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have h₁ : ((L + v : ℕ) : ℝ) ≤ L * (1 + v) := by push_cast; nlinarith
  have h₂ : Real.log (2 + ((L + v : ℕ) : ℝ)) ≤ Real.log (2 + L) * (1 + v) := by
    calc _ ≤ Real.log ((2 + L) * (1 + v)) :=
          Real.log_le_log (by positivity) (by push_cast; nlinarith)
      _ = Real.log (2 + L) + Real.log (1 + v) := Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (2 + L) + v := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (v : ℝ))]
      _ ≤ _ := by nlinarith
  calc B.soft (L + v)
      ≤ B.factor * (L * (1 + v)) * (Real.log (2 + L) * (1 + v)) ^ B.degree := by unfold soft; gcongr
    _ = _ := by unfold soft; rw [mul_pow]; ring

end Budget

/-- `T ∈ poly(v) soft(L+v)`. Exponent and budget are chosen before the input i. -/
def PolySoft {ι : Type*} (L v : ι → ℕ) (T : ι → ℝ) : Prop :=
  ∃ (a : ℕ) (B : Budget), ∀ i, T i ≤ (v i : ℝ) ^ a * B.soft (L i + v i)

namespace PolySoft
variable {ι κ : Type*} {L v : ι → ℕ} {S T : ι → ℝ}

theorem of_le (h : PolySoft L v T) (le : ∀ i, S i ≤ T i) : PolySoft L v S := by
  obtain ⟨a, B, h⟩ := h
  exact ⟨a, B, fun i => (le i).trans (h i)⟩

theorem reindex (h : PolySoft L v T) (g : κ → ι) : PolySoft (L ∘ g) (v ∘ g) (T ∘ g) := by
  obtain ⟨a, B, h⟩ := h
  exact ⟨a, B, fun i => h (g i)⟩

section
variable (hv : ∀ i, 1 ≤ v i)
include hv

omit hv in
theorem size : PolySoft L v (fun i => ((L i + v i : ℕ) : ℝ)) := ⟨0, .unit, fun i => by simp⟩

theorem const (c : ℝ) : PolySoft L v (fun _ => c) := by
  refine ⟨0, Budget.unit.scale (|c| + 1) (by positivity), fun i => ?_⟩
  rw [Budget.soft_scale, Budget.soft_unit, pow_zero, one_mul]
  have : (1 : ℝ) ≤ ((L i + v i : ℕ) : ℝ) := by exact_mod_cast (hv i).trans (Nat.le_add_left _ _)
  nlinarith [le_abs_self c, abs_nonneg c]

theorem add (h : PolySoft L v S) (h' : PolySoft L v T) : PolySoft L v (fun i => S i + T i) := by
  obtain ⟨a, B, h⟩ := h
  obtain ⟨b, D, h'⟩ := h'
  refine ⟨max a b, B.join D, fun i => ?_⟩
  have hi : (1 : ℝ) ≤ v i := by exact_mod_cast hv i
  have h₁ := pow_le_pow_right₀ hi (le_max_left a b)
  have h₂ := pow_le_pow_right₀ hi (le_max_right a b)
  calc S i + T i ≤ (v i : ℝ) ^ a * B.soft _ + (v i : ℝ) ^ b * D.soft _ := add_le_add (h i) (h' i)
    _ ≤ (v i : ℝ) ^ max a b * B.soft (L i + v i) + (v i : ℝ) ^ max a b * D.soft (L i + v i) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (B.soft_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (D.soft_nonneg _))
    _ = (v i : ℝ) ^ max a b * (B.soft (L i + v i) + D.soft (L i + v i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (B.soft_add_le D _) (by positivity)

theorem sum {α : Type*} (s : Finset α) {F : α → ι → ℝ} (h : ∀ x ∈ s, PolySoft L v (F x)) :
    PolySoft L v (fun i => ∑ x ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hv 0
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact add hv (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Substitution: a quasilinear routine applied to data of length m stays in the class. -/
theorem soft_comp {m : ι → ℕ} (h : PolySoft L v (fun i => m i)) (D : Budget) :
    PolySoft L v (fun i => D.soft (m i)) := by
  obtain ⟨e, B, h⟩ := h
  have hB := B.positive
  have hD := D.positive
  have hc : 0 ≤ Real.log (2 + B.factor) := Real.log_nonneg (by linarith)
  set κ := Real.log (2 + B.factor) + (e + 1 + B.degree) + 1 with hκ
  have κpos : 0 < κ := by positivity
  refine ⟨e, ⟨D.factor * B.factor * κ ^ D.degree, by positivity, B.degree + D.degree⟩, fun i => ?_⟩
  set n := L i + v i with hn
  have hn1 : 1 ≤ n := (hv i).trans (Nat.le_add_left _ _)
  have hvn : (v i : ℝ) ≤ 2 + n := by
    have : (v i : ℝ) ≤ n := by exact_mod_cast Nat.le_add_left _ _
    linarith
  have hl := one_le_log hn1
  set l := Real.log (2 + (n : ℝ)) with hl'
  have hln : l ≤ 2 + n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hm : (m i : ℝ) ≤ (v i : ℝ) ^ e * (B.factor * n * l ^ B.degree) := h i
  have big : 2 + (m i : ℝ) ≤ (2 + B.factor) * (2 + (n : ℝ)) ^ (e + 1 + B.degree) := by
    have one : (1 : ℝ) ≤ (2 + (n : ℝ)) ^ (e + 1 + B.degree) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have : (m i : ℝ) ≤ B.factor * (2 + (n : ℝ)) ^ (e + 1 + B.degree) := by
      calc _ ≤ _ := hm
        _ ≤ (2 + (n : ℝ)) ^ e * (B.factor * (2 + n) * (2 + (n : ℝ)) ^ B.degree) := by
          gcongr; linarith
        _ = _ := by ring
    linarith
  have hlog : Real.log (2 + (m i : ℝ)) ≤ κ * l := by
    calc _ ≤ Real.log ((2 + B.factor) * (2 + (n : ℝ)) ^ (e + 1 + B.degree)) :=
          Real.log_le_log (by positivity) big
      _ = Real.log (2 + B.factor) + (e + 1 + B.degree) * l := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ κ * l := by
          rw [hκ]
          nlinarith
  have hlog0 : 0 ≤ Real.log (2 + (m i : ℝ)) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (m i) : (0 : ℝ) ≤ m i)])
  calc D.soft (m i) = D.factor * m i * Real.log (2 + (m i : ℝ)) ^ D.degree := rfl
    _ ≤ D.factor * ((v i : ℝ) ^ e * (B.factor * n * l ^ B.degree)) * (κ * l) ^ D.degree := by gcongr
    _ = _ := by unfold Budget.soft; rw [mul_pow, pow_add]; ring

omit hv in
/-- Polynomially many repetitions only change the exponent of v. -/
theorem mul_poly {K : ι → ℝ} (C : ℝ) (k : ℕ) (hK : ∀ i, 0 ≤ K i ∧ K i ≤ C * (v i : ℝ) ^ k)
    (h : PolySoft L v T) : PolySoft L v (fun i => K i * T i) := by
  obtain ⟨a, B, h⟩ := h
  refine ⟨k + a, B.scale (|C| + 1) (by positivity), fun i => ?_⟩
  have hi : (0 : ℝ) ≤ v i := Nat.cast_nonneg _
  have hs := B.soft_nonneg (L i + v i)
  rw [Budget.soft_scale]
  calc K i * T i ≤ K i * ((v i : ℝ) ^ a * B.soft (L i + v i)) :=
        mul_le_mul_of_nonneg_left (h i) (hK i).1
    _ ≤ ((|C| + 1) * (v i : ℝ) ^ k) * ((v i : ℝ) ^ a * B.soft (L i + v i)) := by
        refine mul_le_mul_of_nonneg_right ((hK i).2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem poly (C : ℝ) (k : ℕ) (h : ∀ i, 0 ≤ T i ∧ T i ≤ C * (v i : ℝ) ^ k) : PolySoft L v T := by
  simpa using mul_poly C k h (const (L := L) hv 1)

/-- Replace the size by an intermediate length already in the class. -/
theorem resize {M : ι → ℕ} (hM : PolySoft L v (fun i => M i)) (h : PolySoft M v T) :
    PolySoft L v T := by
  obtain ⟨a, B, h⟩ := h
  have hs : PolySoft L v (fun i => ((M i + v i : ℕ) : ℝ)) := by
    push_cast
    exact add hv hM (poly hv 1 1 fun i => by simp)
  exact (mul_poly 1 a (fun i => ⟨by positivity, by simp⟩) (soft_comp hv hs B)).of_le h

end

/-- With bounded precision the class is exactly the quasilinear bound of the main theorems. -/
theorem to_soft (h : PolySoft L (fun _ => 1) T) (hL : ∀ i, 1 ≤ L i) :
    ∃ B : Budget, ∀ i, T i ≤ B.soft (L i) := by
  obtain ⟨a, B, h⟩ := h
  refine ⟨B.scale (2 ^ (B.degree + 1)) (by positivity), fun i => (h i).trans ?_⟩
  rw [Budget.soft_scale]
  have := B.soft_split (hL i) 1
  norm_num at this ⊢
  linarith

end PolySoft

namespace Cmd
variable {ι : Type*} {L v : ι → ℕ} {σ τ ρ : ι → Store} {c d : Cmd} {r : ℕ}

/-- One program, uniformly over the family of inputs ι, runs in poly(v) soft(L+v). -/
def Affordable (c : Cmd) (L v : ι → ℕ) (σ τ : ι → Store) : Prop :=
  ∃ (a : ℕ) (B : Budget), ∀ i, ∃ T : ℕ, (T : ℝ) ≤ (v i : ℝ) ^ a * B.soft (L i + v i) ∧
    Runs c (σ i) T (τ i)

theorem affordable_iff : Affordable c L v σ τ ↔
    ∃ T : ι → ℕ, PolySoft L v (fun i => T i) ∧ ∀ i, Runs c (σ i) (T i) (τ i) := by
  constructor
  · rintro ⟨a, B, h⟩
    choose T h h' using h
    exact ⟨T, ⟨a, B, h⟩, h'⟩
  · rintro ⟨T, ⟨a, B, h⟩, h'⟩
    exact ⟨a, B, fun i => ⟨T i, h i, h' i⟩⟩

namespace Affordable

theorem reindex {κ : Type*} (h : Affordable c L v σ τ) (g : κ → ι) :
    Affordable c (L ∘ g) (v ∘ g) (σ ∘ g) (τ ∘ g) := by
  obtain ⟨a, B, h⟩ := h
  exact ⟨a, B, fun i => h (g i)⟩

theorem rename {f : ℕ → ℕ} (hf : Function.Injective f) (h : Affordable c L v σ τ)
    (κ : ι → Store) : Affordable (c.rename f) L v (fun i => graft f (σ i) (κ i))
      (fun i => graft f (τ i) (κ i)) := by
  obtain ⟨a, B, h⟩ := h
  refine ⟨a, B, fun i => ?_⟩
  obtain ⟨T, hT, h⟩ := h i
  exact ⟨T, hT, h.rename hf _⟩

section
variable (hv : ∀ i, 1 ≤ v i)
include hv

theorem seq (h : Affordable c L v σ τ) (h' : Affordable d L v τ ρ) :
    Affordable (c ;; d) L v σ ρ := by
  obtain ⟨S, hS, h⟩ := affordable_iff.mp h
  obtain ⟨T, hT, h'⟩ := affordable_iff.mp h'
  exact affordable_iff.mpr ⟨fun i => S i + T i, by simpa using hS.add hv hT,
    fun i => (h i).seq (h' i)⟩

/-- The two parts of a case distinction may have different proofs and constants. -/
theorem cases (P : ι → Prop)
    (h : Affordable c (fun i : {i // P i} => L i) (fun i => v i) (fun i => σ i) (fun i => τ i))
    (h' : Affordable c (fun i : {i // ¬P i} => L i) (fun i => v i) (fun i => σ i) (fun i => τ i)) :
    Affordable c L v σ τ := by
  obtain ⟨a, B, h⟩ := h
  obtain ⟨b, D, h'⟩ := h'
  refine ⟨max a b, B.join D, fun i => ?_⟩
  have hi : (1 : ℝ) ≤ v i := by exact_mod_cast hv i
  by_cases p : P i
  · obtain ⟨T, hT, r⟩ := h ⟨i, p⟩
    exact ⟨T, hT.trans (mul_le_mul (pow_le_pow_right₀ hi (le_max_left a b))
      (B.soft_le_join_left D _) (B.soft_nonneg _) (by positivity)), r⟩
  · obtain ⟨T, hT, r⟩ := h' ⟨i, p⟩
    exact ⟨T, hT.trans (mul_le_mul (pow_le_pow_right₀ hi (le_max_right a b))
      (B.soft_le_join_right D _) (D.soft_nonneg _) (by positivity)), r⟩

theorem branch {e z o : Cmd}
    (he : Affordable e (fun i : {i // σ i r = []} => L i) (fun i => v i)
      (fun i => σ i) (fun i => τ i))
    (hz : Affordable z (fun i : {i // ∃ l, σ i r = false :: l} => L i) (fun i => v i)
      (fun i => σ i) (fun i => τ i))
    (ho : Affordable o (fun i : {i // ∃ l, σ i r = true :: l} => L i) (fun i => v i)
      (fun i => σ i) (fun i => τ i)) :
    Affordable (Cmd.branch r e z o) L v σ τ := by
  have lift : ∀ {P : ι → Prop} {x : Cmd}, Affordable x (fun i : {i // P i} => L i) (fun i => v i)
      (fun i => σ i) (fun i => τ i) → (∀ i, P i → select (σ i r) e z o = x) →
      Affordable (Cmd.branch r e z o) (fun i : {i // P i} => L i) (fun i => v i)
        (fun i => σ i) (fun i => τ i) := by
    intro P x h eq
    obtain ⟨T, hT, h⟩ := affordable_iff.mp h
    refine affordable_iff.mpr ⟨fun i => T i + 1, ?_, fun i => .branch (by rw [eq i i.2]; exact h i)⟩
    simpa using PolySoft.add (fun i : {i // P i} => hv i) hT
      (PolySoft.const (L := fun i : {i // P i} => L i) (fun i => hv i) 1)
  have he' := lift he fun i h => by rw [h]; rfl
  have hz' := lift hz fun i h => by obtain ⟨l, h⟩ := h; rw [h]; rfl
  have ho' := lift ho fun i h => by obtain ⟨l, h⟩ := h; rw [h]; rfl
  have last : ∀ i, σ i r ≠ [] → (¬∃ l, σ i r = false :: l) → ∃ l, σ i r = true :: l := by
    intro i h h'
    match e : σ i r with
    | [] => exact absurd e h
    | false :: l => exact absurd ⟨l, e⟩ h'
    | true :: l => exact ⟨l, rfl⟩
  exact cases hv _ he' (cases (fun i => hv i) (fun i => ∃ l, σ i r = false :: l)
    (hz'.reindex fun i : {i : {i // σ i r ≠ []} // ∃ l, σ i r = false :: l} => ⟨i.1.1, i.2⟩)
    (ho'.reindex fun i : {i : {i // σ i r ≠ []} // ¬∃ l, σ i r = false :: l} =>
      ⟨i.1.1, last _ i.1.2 i.2⟩))

/-- General iteration: the number of guard tests and the summed bodies are charged. -/
theorem loop_sum {K : ι → ℕ} {s : ι → ℕ → Store} {T : ι → ℕ → ℕ}
    (live : ∀ i, ∀ j < K i, s i j r ≠ []) (dead : ∀ i, s i (K i) r = [])
    (body : ∀ i, ∀ j < K i, Runs c (s i j) (T i j) (s i (j + 1)))
    (cost : PolySoft L v (fun i => ((∑ j ∈ Finset.range (K i), T i j + K i : ℕ) : ℝ))) :
    Affordable (Cmd.loop r c) L v (fun i => s i 0) (fun i => s i (K i)) := by
  refine affordable_iff.mpr ⟨fun i => ∑ j ∈ Finset.range (K i), T i j + K i + 1, ?_,
    fun i => .loop (live i) (dead i) (body i)⟩
  simpa using cost.add hv (PolySoft.const hv 1)

/-- Polynomially many iterations with uniformly affordable bodies. -/
theorem loop {K : ι → ℕ} {s : ι → ℕ → Store} (C k : ℕ) (hK : ∀ i, K i ≤ C * v i ^ k)
    (live : ∀ i, ∀ j < K i, s i j r ≠ []) (dead : ∀ i, s i (K i) r = [])
    (body : Affordable c (fun x : {x : ι × ℕ // x.2 < K x.1} => L x.1.1) (fun x => v x.1.1)
      (fun x => s x.1.1 x.1.2) (fun x => s x.1.1 (x.1.2 + 1))) :
    Affordable (Cmd.loop r c) L v (fun i => s i 0) (fun i => s i (K i)) := by
  obtain ⟨a, B, body⟩ := body
  let T : ι → ℕ := fun i => ⌊(v i : ℝ) ^ a * B.soft (L i + v i)⌋₊
  refine loop_sum hv (T := fun i _ => T i) live dead (fun i j hj => ?_) ?_
  · obtain ⟨S, hS, h⟩ := body ⟨(i, j), hj⟩
    exact h.mono (Nat.le_floor hS)
  · have hT : PolySoft L v (fun i => (T i : ℝ) + 1) :=
      PolySoft.add hv ⟨a, B, fun i => Nat.floor_le (mul_nonneg (by positivity) (B.soft_nonneg _))⟩
        (PolySoft.const hv 1)
    refine (hT.mul_poly C k (K := fun i => K i) fun i => ⟨by positivity, ?_⟩).of_le fun i => ?_
    · exact_mod_cast hK i
    · simp [mul_add]

/-- Chain routines whose costs are measured in the length of intermediate data. -/
theorem resize {M : ι → ℕ} (hM : PolySoft L v (fun i => M i)) (h : Affordable c M v σ τ) :
    Affordable c L v σ τ := by
  obtain ⟨T, hT, h⟩ := affordable_iff.mp h
  exact affordable_iff.mpr ⟨T, PolySoft.resize hv hM hT, h⟩

/-- Outputs of affordable programs have affordable length. -/
theorem length (h : Affordable c L v σ τ) (r : ℕ)
    (hσ : PolySoft L v (fun i => (σ i r).length)) : PolySoft L v (fun i => (τ i r).length) := by
  obtain ⟨T, hT, h⟩ := affordable_iff.mp h
  exact (hσ.add hv hT).of_le fun i => by exact_mod_cast (h i).length_le r

end
end Affordable
end Cmd

end EntropyFiber
