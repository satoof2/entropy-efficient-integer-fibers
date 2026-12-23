module
public import EntropyFiber.Division
public import EntropyFiber.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Ticket 23: computing all widths in binary

Chapter 11.2. A width is computed from the fixed products for `ρ = r_g(1)`, the leading
bit of `M`, and one integer comparison. No point beyond the first step of a ray is evaluated.

* `Op`, `compile`: straight-line integer programs on the bit machine of ticket 05. Every value
  is a signed word in its own register; addition, subtraction and multiplication are the
  verified EXT-07/EXT-08 programs. Two linear-time leading-bit operations produce powers of two.
* `Expr`: expression trees compiled to such programs, with machine time `soft` in the input
  length for every fixed tree.
* `widthE`: the expression for one direction, proved equal to `2 ^ Ray.widthExp`.
* `program`: all widths, the label weights `V_j` and `W` for one encoded fan.
-/

@[expose] public section
namespace EntropyFiber.WidthCost
open Cmd Division

/-! ## Straight-line integer programs -/

/-- Number of magnitude digits of the signed word. -/
def len (z : ℤ) : ℕ := max 1 z.natAbs.size

theorem one_le_len (z : ℤ) : 1 ≤ len z := le_max_left _ _

theorem length_intBits_len (z : ℤ) : (intBits z).length = 1 + len z := length_intBits z

theorem length_natBits_len (z : ℤ) : (natBits z.natAbs).length = len z := length_natBits _

def get (vs : List ℤ) (i : ℕ) : ℤ := vs.getD i 0

theorem get_append {vs : List ℤ} {i : ℕ} (hi : i < vs.length) (ws : List ℤ) :
    get (vs ++ ws) i = get vs i := by
  simp [get, List.getElem?_append_left hi]

theorem get_append_right (vs ws : List ℤ) (x : ℤ) :
    get (vs ++ x :: ws) vs.length = x := by
  simp [get]

/-- One instruction. Indices name earlier registers. -/
inductive Op where
  | const (z : ℤ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  /-- The value of `i` if the value of `k` is negative, else the value of `j`. -/
  | sel (k i j : ℕ)
  /-- `2 ^ ⌊(len - 1)/2⌋`: the leading bit of `M` gives `T`. -/
  | half (i : ℕ)
  /-- `2 ^ (len i - len j)`: the difference of leading-bit positions. -/
  | gap (i j : ℕ)

namespace Op

def eval (vs : List ℤ) : Op → ℤ
  | const z => z
  | add i j => get vs i + get vs j
  | sub i j => get vs i - get vs j
  | mul i j => get vs i * get vs j
  | sel k i j => if get vs k < 0 then get vs i else get vs j
  | half i => 2 ^ ((len (get vs i) - 1) / 2)
  | gap i j => 2 ^ (len (get vs i) - len (get vs j))

def Wf (n : ℕ) : Op → Prop
  | const _ => True
  | add i j | sub i j | mul i j | gap i j => i < n ∧ j < n
  | sel k i j => k < n ∧ i < n ∧ j < n
  | half i => i < n

end Op

def run (vs : List ℤ) : List Op → List ℤ
  | [] => vs
  | o :: p => run (vs ++ [o.eval vs]) p

def Wf (n : ℕ) : List Op → Prop
  | [] => True
  | o :: p => o.Wf n ∧ Wf (n + 1) p

theorem run_append (vs : List ℤ) (p q : List Op) : run vs (p ++ q) = run (run vs p) q := by
  induction p generalizing vs with
  | nil => rfl
  | cons o p ih => exact ih _

theorem length_run (vs : List ℤ) (p : List Op) : (run vs p).length = vs.length + p.length := by
  induction p generalizing vs with
  | nil => rfl
  | cons o p ih => simp [run, ih]; omega

theorem run_prefix (vs : List ℤ) (p : List Op) : ∃ out, run vs p = vs ++ out := by
  induction p generalizing vs with
  | nil => exact ⟨[], by simp [run]⟩
  | cons o p ih =>
    obtain ⟨out, h⟩ := ih (vs ++ [o.eval vs])
    exact ⟨o.eval vs :: out, by simp [run, h]⟩

theorem wf_append {n : ℕ} {p q : List Op} (hp : Wf n p) (hq : Wf (n + p.length) q) :
    Wf n (p ++ q) := by
  induction p generalizing n with
  | nil => simpa using hq
  | cons o p ih =>
    refine ⟨hp.1, ih hp.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using hq

/-! ## Machine code for one instruction -/

def frame (vs : List ℤ) : Store := fun r => if r < vs.length then intBits (get vs r) else []

theorem frame_lt {vs : List ℤ} {r : ℕ} (h : r < vs.length) : frame vs r = intBits (get vs r) :=
  ite_eq_left h

theorem frame_ge {vs : List ℤ} {r : ℕ} (h : vs.length ≤ r) : frame vs r = [] :=
  ite_eq_right (by omega)

theorem frame_snoc (vs : List ℤ) (x : ℤ) :
    frame (vs ++ [x]) = Function.update (frame vs) vs.length (intBits x) := by
  funext r
  have hl : (vs ++ [x]).length = vs.length + 1 := by simp
  rcases lt_trichotomy r vs.length with h | h | h
  · rw [Function.update_of_ne (by omega), frame_lt h, frame_lt (by omega), get_append h]
  · subst h; simp [frame, get]
  · rw [Function.update_of_ne (by omega), frame_ge (by omega), frame_ge (by omega)]

/-- Push a word so that its head ends on top. -/
def pushList (r : ℕ) : List Bool → Cmd
  | [] => .skip
  | a :: l => pushList r l ;; .push r a

theorem pushList_runs (r : ℕ) (l : List Bool) (σ : Store) :
    Runs (pushList r l) σ l.length (Function.update σ r (l ++ σ r)) := by
  induction l generalizing σ with
  | nil => simpa [pushList] using (Runs.skip (σ := σ))
  | cons a l ih =>
    refine ((ih σ).seq (Runs.push (r := r) (a := a))).congr ?_
    simp

/-- Multiplication time from the verified EXT-07 program, uniform in the total length. -/
noncomputable def mulBudget : Budget := (uniform_mul fastMultiply).choose

noncomputable def mulTime : ℕ → ℕ := (uniform_mul fastMultiply).choose_spec.choose

theorem mulTime_spec (n : ℕ) : (mulTime n : ℝ) ≤ mulBudget.soft n ∧
    ∀ p, argLength p ≤ n → Runs fastMultiply.cleanProgram (operands p) (mulTime n)
      (resultStore p) :=
  (uniform_mul fastMultiply).choose_spec.choose_spec n

def selCmd (k i j d : ℕ) : Cmd :=
  .branch k (copy j d (d + 1)) (copy j d (d + 1)) (copy i d (d + 1))

def halfCmd (i d : ℕ) : Cmd :=
  copy i d (d + 1) ;; .pop d ;; .pop d ;; halve d (d + 1) ;; makePower (d + 1) d (d + 2) ;;
    clear (d + 1)

def gapCmd (i j d : ℕ) : Cmd :=
  copy i d (d + 1) ;; .pop d ;; copy j (d + 1) (d + 2) ;; .pop (d + 1) ;;
    truncateLoop d (d + 1) ;; makePower d (d + 1) (d + 2) ;; clear d ;;
    copy (d + 1) d (d + 2) ;; clear (d + 1)

namespace Op

def cmd (d : ℕ) : Op → Cmd
  | const z => pushList d (intBits z)
  | add i j => wordCall (Multiply.Stack.arithCmd false) i j d
  | sub i j => wordCall (Multiply.Stack.arithCmd true) i j d
  | mul i j => fastMultiply.call i j d
  | sel k i j => selCmd k i j d
  | half i => halfCmd i d
  | gap i j => gapCmd i j d

/-- Machine time of one instruction on the current registers. -/
noncomputable def time (vs : List ℤ) : Op → ℕ
  | const z => (intBits z).length
  | add i j | sub i j => 235 * argLength (get vs i, get vs j) + 230
  | mul i j => 9 * argLength (get vs i, get vs j) + 4 + mulTime (argLength (get vs i, get vs j))
  | sel _ i j => 9 * (1 + max (len (get vs i)) (len (get vs j))) + 3
  | half i => 40 * len (get vs i) + 40
  | gap i j => 40 * (len (get vs i) + len (get vs j)) + 40

end Op

theorem natBits_ne_nil (n : ℕ) : natBits n ≠ [] := by
  intro h; have := congrArg List.length h; rw [length_natBits] at this; simp at this

theorem sel_runs (vs : List ℤ) (k i j : ℕ) (hk : k < vs.length) (hi : i < vs.length)
    (hj : j < vs.length) :
    Runs (selCmd k i j vs.length) (frame vs)
      (9 * (1 + max (len (get vs i)) (len (get vs j))) + 3)
      (frame (vs ++ [if get vs k < 0 then get vs i else get vs j])) := by
  rw [frame_snoc]
  obtain ⟨d, hd⟩ : ∃ d, vs.length = d := ⟨_, rfl⟩
  rw [hd]
  rw [hd] at hk hi hj
  have h1 : frame vs (d + 1) = [] := frame_ge (by omega)
  have h0 : frame vs d = [] := frame_ge (by omega)
  have cp (a : ℕ) (ha : a < d) := copy_runs (a := a) (b := d) (t := d + 1) (by omega) (by omega)
    (by omega) (frame vs) h1
  unfold selCmd
  by_cases hneg : get vs k < 0
  · rw [ite_eq_left hneg]
    refine Runs.branch (T := 9 * (1 + max (len (get vs i)) (len (get vs j))) + 2) ?_
    have hsel : frame vs k = true :: natBits (get vs k).natAbs := by
      rw [frame_lt (by omega), intBits, decide_eq_true hneg]
    rw [hsel]
    refine ((cp i hi).mono ?_).congr ?_
    · rw [frame_lt (by omega), length_intBits_len]; omega
    · rw [h0, List.append_nil, frame_lt (by omega)]
  · rw [ite_eq_right hneg]
    refine Runs.branch (T := 9 * (1 + max (len (get vs i)) (len (get vs j))) + 2) ?_
    have hsel : frame vs k = false :: natBits (get vs k).natAbs := by
      rw [frame_lt (by omega), intBits, decide_eq_false hneg]
    rw [hsel]
    refine ((cp j hj).mono ?_).congr ?_
    · rw [frame_lt (by omega), length_intBits_len]; omega
    · rw [h0, List.append_nil, frame_lt (by omega)]

theorem half_runs (vs : List ℤ) (i : ℕ) (hi : i < vs.length) :
    Runs (halfCmd i vs.length) (frame vs) (40 * len (get vs i) + 40)
      (frame (vs ++ [2 ^ ((len (get vs i) - 1) / 2)])) := by
  rw [frame_snoc]
  obtain ⟨d, hd⟩ : ∃ d, vs.length = d := ⟨_, rfl⟩
  rw [hd]
  rw [hd] at hi
  obtain ⟨v, hv⟩ : ∃ v, get vs i = v := ⟨_, rfl⟩
  rw [hv]
  have e (r : ℕ) (hr : d ≤ r) : frame vs r = [] := frame_ge (by omega)
  have h1 := copy_runs (a := i) (b := d) (t := d + 1) (by omega) (by omega) (by omega) (frame vs)
    (e _ (by omega))
  rw [e d le_rfl, List.append_nil, frame_lt (by omega), hv] at h1
  have h2 := Runs.pop (σ := Function.update (frame vs) d (intBits v)) (r := d)
  have h3 := Runs.pop (σ := Function.update (Function.update (frame vs) d (intBits v)) d
    (natBits v.natAbs)) (r := d)
  simp only [Function.update_self, intBits, List.tail_cons, Function.update_idem] at h2 h3
  have hq : (natBits v.natAbs).tail.length = len v - 1 := by
    rw [List.length_tail, length_natBits_len]
  have h4 := halve_runs (Function.update (frame vs) d (natBits v.natAbs).tail) d (d + 1)
    (by omega)
  simp only [Function.update_self, Function.update_idem, hq,
    Function.update_of_ne (show d + 1 ≠ d by omega), e (d + 1) (by omega), List.append_nil] at h4
  have h5 := power_runs (Function.update (Function.update (frame vs) d []) (d + 1)
      (List.replicate ((len v - 1) / 2) false)) (d + 1) d (d + 2) (by omega) (by omega) (by omega)
    (by simp)
    (by simp [
      e (d + 2) (by omega)])
  simp only [Function.update_self, List.length_replicate] at h5
  have h6 := clear_runs (d + 1) (Function.update (Function.update (Function.update (frame vs) d [])
    (d + 1) (List.replicate ((len v - 1) / 2) false)) d (intBits (2 ^ ((len v - 1) / 2))))
  simp only [Function.update_of_ne (show d + 1 ≠ d by omega), Function.update_self,
    List.length_replicate] at h6
  refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).mono ?_).congr ?_
  · rw [length_intBits_len]
    omega
  · funext r
    by_cases r1 : r = d + 1
    · subst r1; simp [e (d + 1) (by omega)]
    by_cases r0 : r = d
    · rw [r0]; simp
    simp [r1, r0]

theorem gap_runs (vs : List ℤ) (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length) :
    Runs (gapCmd i j vs.length) (frame vs) (40 * (len (get vs i) + len (get vs j)) + 40)
      (frame (vs ++ [2 ^ (len (get vs i) - len (get vs j))])) := by
  rw [frame_snoc]
  obtain ⟨d, hd⟩ : ∃ d, vs.length = d := ⟨_, rfl⟩
  rw [hd]
  rw [hd] at hi hj
  obtain ⟨v, hv⟩ : ∃ v, get vs i = v := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, get vs j = u := ⟨_, rfl⟩
  rw [hv, hu]
  have e (r : ℕ) (hr : d ≤ r) : frame vs r = [] := frame_ge (by omega)
  have h1 := copy_runs (a := i) (b := d) (t := d + 1) (by omega) (by omega) (by omega) (frame vs)
    (e _ (by omega))
  rw [e d le_rfl, List.append_nil, frame_lt (by omega), hv] at h1
  have h2 := Runs.pop (σ := Function.update (frame vs) d (intBits v)) (r := d)
  simp only [Function.update_self, intBits, List.tail_cons, Function.update_idem] at h2
  set s2 := Function.update (frame vs) d (natBits v.natAbs) with hs2
  have h3 := copy_runs (a := j) (b := d + 1) (t := d + 2) (by omega) (by omega) (by omega) s2
    (by simp [s2, e (d + 2) (by omega)])
  have hs2j : s2 j = intBits u := by
    simp [s2, Function.update_of_ne (show j ≠ d by omega), frame_lt (show j < vs.length by omega),
      hu]
  have hs21 : s2 (d + 1) = [] := by
    simp [s2, e (d + 1) (by omega)]
  rw [hs2j, hs21, List.append_nil] at h3
  set s3 := Function.update s2 (d + 1) (intBits u) with hs3
  have h4 := Runs.pop (σ := s3) (r := d + 1)
  have hs31 : (s3 (d + 1)).tail = natBits u.natAbs := by simp [s3, intBits]
  rw [hs31] at h4
  set s4 := Function.update s3 (d + 1) (natBits u.natAbs) with hs4
  have h5 := truncate_runs d (d + 1) (by omega) s4
  have hs4d : s4 d = natBits v.natAbs := by
    simp [s4, s3, s2]
  have hs41 : s4 (d + 1) = natBits u.natAbs := by simp [s4]
  rw [hs4d, hs41, length_natBits_len] at h5
  set s5 := Function.update (Function.update s4 (d + 1) []) d ((natBits v.natAbs).drop (len u))
    with hs5
  have hlen : ((natBits v.natAbs).drop (len u)).length = len v - len u := by
    rw [List.length_drop, length_natBits_len]
  have h6 := power_runs s5 d (d + 1) (d + 2) (by omega) (by omega) (by omega)
    (by simp [s5])
    (by simp [s5, s4, s3, s2,
      e (d + 2) (by omega)])
  have hs5d : s5 d = (natBits v.natAbs).drop (len u) := by simp [s5]
  rw [hs5d, hlen] at h6
  set s6 := Function.update s5 (d + 1) (intBits (2 ^ (len v - len u))) with hs6
  have h7 := clear_runs d s6
  have hs6d : s6 d = (natBits v.natAbs).drop (len u) := by
    simp [s6, hs5d]
  rw [hs6d, hlen] at h7
  set s7 := Function.update s6 d [] with hs7
  have h8 := copy_runs (a := d + 1) (b := d) (t := d + 2) (by omega) (by omega) (by omega) s7
    (by simp [s7, s6, s5, s4, s3, s2,
      e (d + 2) (by omega)])
  have hs71 : s7 (d + 1) = intBits (2 ^ (len v - len u)) := by
    simp [s7, s6]
  have hs7d : s7 d = [] := by simp [s7]
  rw [hs71, hs7d, List.append_nil] at h8
  set s8 := Function.update s7 d (intBits (2 ^ (len v - len u))) with hs8
  have h9 := clear_runs (d + 1) s8
  have hs81 : s8 (d + 1) = intBits (2 ^ (len v - len u)) := by
    simp [s8, hs71]
  rw [hs81] at h9
  have hpow : len ((2 : ℤ) ^ (len v - len u)) = len v - len u + 1 := by
    rw [len, show ((2 : ℤ) ^ (len v - len u)).natAbs = 2 ^ (len v - len u) by simp,
      Nat.size_pow]
    omega
  refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9)))))))).mono
    ?_).congr ?_
  · rw [length_intBits_len, length_intBits_len, length_intBits_len, hpow]
    have := one_le_len v
    have := one_le_len u
    omega
  · funext r
    by_cases r1 : r = d + 1
    · subst r1; simp [e (d + 1) (by omega)]
    by_cases r0 : r = d
    · rw [r0]; simp [s8]
    by_cases r2 : r = j
    · simp [s8, s7, s6, s5, s4, s3, s2, r1, r0]
    simp [s8, s7, s6, s5, s4, s3, s2, r1, r0]

theorem Op.runs (vs : List ℤ) (o : Op) (h : o.Wf vs.length) :
    Runs (o.cmd vs.length) (frame vs) (o.time vs) (frame (vs ++ [o.eval vs])) := by
  have hz (r : ℕ) (hr : vs.length ≤ r) : frame vs r = [] := frame_ge hr
  cases o with
  | const z =>
    refine (pushList_runs _ _ _).congr ?_
    rw [frame_snoc, hz _ le_rfl, List.append_nil]; rfl
  | add i j =>
    refine (arith_call false (get vs i) (get vs j) (frame vs) i j vs.length h.1 h.2
      (frame_lt h.1) (frame_lt h.2) hz).congr ?_
    rw [frame_snoc]; rfl
  | sub i j =>
    refine (arith_call true (get vs i) (get vs j) (frame vs) i j vs.length h.1 h.2
      (frame_lt h.1) (frame_lt h.2) hz).congr ?_
    rw [frame_snoc]; rfl
  | mul i j =>
    refine (fastMultiply.call_runs (get vs i, get vs j) _
      ((mulTime_spec _).2 _ le_rfl) (frame vs) i j vs.length h.1 h.2
      (frame_lt h.1) (frame_lt h.2) hz).congr ?_
    rw [frame_snoc]; rfl
  | sel k i j => exact sel_runs vs k i j h.1 h.2.1 h.2.2
  | half i => exact half_runs vs i h
  | gap i j => exact gap_runs vs i j h.1 h.2

/-! ## Whole programs -/

def compile (d : ℕ) : List Op → Cmd
  | [] => .skip
  | o :: p => o.cmd d ;; compile (d + 1) p

noncomputable def progTime (vs : List ℤ) : List Op → ℕ
  | [] => 0
  | o :: p => o.time vs + progTime (vs ++ [o.eval vs]) p

theorem progTime_append (vs : List ℤ) (p q : List Op) :
    progTime vs (p ++ q) = progTime vs p + progTime (run vs p) q := by
  induction p generalizing vs with
  | nil => simp [progTime, run]
  | cons o p ih => simp [progTime, run, ih]; omega

theorem compile_runs (vs : List ℤ) (p : List Op) (h : Wf vs.length p) :
    Runs (compile vs.length p) (frame vs) (progTime vs p) (frame (run vs p)) := by
  induction p generalizing vs with
  | nil => exact Runs.skip
  | cons o p ih =>
    have h2 := ih (vs ++ [o.eval vs]) (by simpa using h.2)
    simp only [List.length_append, List.length_singleton] at h2
    exact (o.runs vs h.1).seq h2

/-! ## Expression trees -/

inductive Expr where
  | var (i : ℕ)
  | const (z : ℤ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | sel (k a b : Expr)
  | half (a : Expr)
  | gap (a b : Expr)

namespace Expr

def val (vs : List ℤ) : Expr → ℤ
  | var i => get vs i
  | const z => z
  | add a b => a.val vs + b.val vs
  | sub a b => a.val vs - b.val vs
  | mul a b => a.val vs * b.val vs
  | sel k a b => if k.val vs < 0 then a.val vs else b.val vs
  | half a => 2 ^ ((len (a.val vs) - 1) / 2)
  | gap a b => 2 ^ (len (a.val vs) - len (b.val vs))

/-- All variables are below n. -/
def Vars (n : ℕ) : Expr → Prop
  | var i => i < n
  | const _ => True
  | add a b | sub a b | mul a b | gap a b => Vars n a ∧ Vars n b
  | sel k a b => Vars n k ∧ Vars n a ∧ Vars n b
  | half a => Vars n a

/-- Every variable has at most S magnitude digits. -/
def Small (vs : List ℤ) (S : ℕ) : Expr → Prop
  | var i => len (get vs i) ≤ S
  | const _ => True
  | add a b | sub a b | mul a b | gap a b => Small vs S a ∧ Small vs S b
  | sel k a b => Small vs S k ∧ Small vs S a ∧ Small vs S b
  | half a => Small vs S a

/-- Instructions and the register of the result, starting at register n. -/
def ops : Expr → ℕ → List Op × ℕ
  | var i, _ => ([], i)
  | const z, n => ([.const z], n)
  | add a b, n =>
    let A := a.ops n
    let B := b.ops (n + A.1.length)
    (A.1 ++ B.1 ++ [.add A.2 B.2], n + A.1.length + B.1.length)
  | sub a b, n =>
    let A := a.ops n
    let B := b.ops (n + A.1.length)
    (A.1 ++ B.1 ++ [.sub A.2 B.2], n + A.1.length + B.1.length)
  | mul a b, n =>
    let A := a.ops n
    let B := b.ops (n + A.1.length)
    (A.1 ++ B.1 ++ [.mul A.2 B.2], n + A.1.length + B.1.length)
  | gap a b, n =>
    let A := a.ops n
    let B := b.ops (n + A.1.length)
    (A.1 ++ B.1 ++ [.gap A.2 B.2], n + A.1.length + B.1.length)
  | sel k a b, n =>
    let K := k.ops n
    let A := a.ops (n + K.1.length)
    let B := b.ops (n + K.1.length + A.1.length)
    (K.1 ++ A.1 ++ B.1 ++ [.sel K.2 A.2 B.2], n + K.1.length + A.1.length + B.1.length)
  | half a, n =>
    let A := a.ops n
    (A.1 ++ [.half A.2], n + A.1.length)

/-- Linear growth factor of the result length. -/
def coef : Expr → ℕ
  | var _ => 1
  | const z => len z
  | add a b | sub a b | mul a b | gap a b => coef a + coef b
  | sel k a b => coef k + coef a + coef b
  | half a => coef a

def nodes : Expr → ℕ
  | var _ => 0
  | const _ => 1
  | add a b | sub a b | mul a b | gap a b => nodes a + nodes b + 1
  | sel k a b => nodes k + nodes a + nodes b + 1
  | half a => nodes a + 1

def size : Expr → ℕ
  | var _ | const _ => 1
  | add a b | sub a b | mul a b | gap a b => size a + size b + 1
  | sel k a b => size k + size a + size b + 1
  | half a => size a + 1

theorem one_le_coef : ∀ e : Expr, 1 ≤ coef e
  | var _ => le_rfl
  | const z => one_le_len z
  | add a _ | sub a _ | mul a _ | gap a _ => (one_le_coef a).trans (Nat.le_add_right _ _)
  | sel _ a _ => by have := one_le_coef a; simp only [coef]; omega
  | half a => one_le_coef a

theorem val_append {vs : List ℤ} (ws : List ℤ) (e : Expr) (h : e.Vars vs.length) :
    e.val (vs ++ ws) = e.val vs := by
  induction e with
  | var i => exact get_append h ws
  | const _ => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | gap a b iha ihb =>
    simp only [val, iha h.1, ihb h.2]
  | sel k a b ihk iha ihb => simp only [val, ihk h.1, iha h.2.1, ihb h.2.2]
  | half a iha => simp only [val, iha h]

theorem vars_mono {n k : ℕ} (hk : n ≤ k) (e : Expr) (h : e.Vars n) : e.Vars k := by
  induction e with
  | var i => exact lt_of_lt_of_le h hk
  | const _ => trivial
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | gap a b iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | sel k a b ihk iha ihb => exact ⟨ihk h.1, iha h.2.1, ihb h.2.2⟩
  | half a iha => exact iha h

theorem small_append {vs : List ℤ} (ws : List ℤ) {S : ℕ} (e : Expr) (h : e.Vars vs.length) :
    e.Small (vs ++ ws) S ↔ e.Small vs S := by
  induction e with
  | var i => simp only [Small, get_append h ws]
  | const _ => exact Iff.rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | gap a b iha ihb =>
    simp only [Small, iha h.1, ihb h.2]
  | sel k a b ihk iha ihb => simp only [Small, ihk h.1, iha h.2.1, ihb h.2.2]
  | half a iha => simp only [Small, iha h]

theorem len_add (x y : ℤ) : len (x + y) ≤ max (len x) (len y) + 1 := by
  have hx := Nat.lt_size_self x.natAbs
  have hy := Nat.lt_size_self y.natAbs
  have : (x + y).natAbs < 2 ^ (max (len x) (len y) + 1) := by
    have h1 : x.natAbs < 2 ^ max (len x) (len y) :=
      lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos ((le_max_right _ _).trans (le_max_left _ _)))
    have h2 : y.natAbs < 2 ^ max (len x) (len y) :=
      lt_of_lt_of_le hy (Nat.pow_le_pow_right two_pos ((le_max_right _ _).trans (le_max_right _ _)))
    have := Int.natAbs_add_le x y
    rw [pow_succ]; omega
  exact max_le (by omega) (Nat.size_le.mpr this)

theorem len_sub (x y : ℤ) : len (x - y) ≤ max (len x) (len y) + 1 := by
  have := len_add x (-y)
  simpa [sub_eq_add_neg, len] using this

theorem len_mul (x y : ℤ) : len (x * y) ≤ len x + len y := by
  have hx := Nat.lt_size_self x.natAbs
  have hy := Nat.lt_size_self y.natAbs
  refine max_le (by unfold len; omega) (Nat.size_le.mpr ?_)
  rw [Int.natAbs_mul, pow_add]
  calc x.natAbs * y.natAbs < 2 ^ len x * 2 ^ len y := by
        apply Nat.mul_lt_mul'' (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (le_max_right _ _)))
          (lt_of_lt_of_le hy (Nat.pow_le_pow_right two_pos (le_max_right _ _)))
    _ = _ := rfl

theorem len_pow (c : ℕ) : len ((2 : ℤ) ^ c) = c + 1 := by
  rw [len, show ((2 : ℤ) ^ c).natAbs = 2 ^ c by simp, Nat.size_pow]; omega

theorem len_val {vs : List ℤ} {S : ℕ} (e : Expr) (h : e.Small vs S) :
    len (e.val vs) ≤ e.coef * (S + 1) := by
  induction e with
  | var i => simp only [val, coef]; exact h.trans (by omega)
  | const z => simp only [val, coef]; nlinarith
  | add a b iha ihb =>
    have ha := iha h.1; have hb := ihb h.2
    have h1 := one_le_coef a; have h2 := one_le_coef b
    refine (len_add _ _).trans ?_
    simp only [coef, add_mul]
    have : 1 ≤ coef b * (S + 1) := by nlinarith
    have : 1 ≤ coef a * (S + 1) := by nlinarith
    omega
  | sub a b iha ihb =>
    have ha := iha h.1; have hb := ihb h.2
    have h1 := one_le_coef a; have h2 := one_le_coef b
    refine (len_sub _ _).trans ?_
    simp only [coef, add_mul]
    have : 1 ≤ coef b * (S + 1) := by nlinarith
    have : 1 ≤ coef a * (S + 1) := by nlinarith
    omega
  | mul a b iha ihb =>
    have ha := iha h.1; have hb := ihb h.2
    refine (len_mul _ _).trans ?_
    simp only [coef, add_mul]; omega
  | sel k a b _ iha ihb =>
    have ha := iha h.2.1; have hb := ihb h.2.2
    simp only [val, coef, add_mul]
    split <;> nlinarith
  | half a iha =>
    have ha := iha h
    simp only [val, coef, len_pow]
    have := one_le_len (a.val vs)
    omega
  | gap a b iha _ =>
    have ha := iha h.1
    have : 1 ≤ coef b * (S + 1) := by have := one_le_coef b; nlinarith
    simp only [val, coef, len_pow, add_mul]
    omega

/-- One budget for every instruction, in the total length of its operands. -/
noncomputable def opBudget : Budget := (Budget.unit.scale 400 (by norm_num)).join mulBudget

theorem time_le_add (x y : ℤ) {R : ℕ} (hx : len x ≤ R) (hy : len y ≤ R) :
    ((235 * argLength (x, y) + 230 : ℕ) : ℝ) ≤ opBudget.soft (2 * R + 2) := by
  refine le_trans ?_ (Budget.soft_le_join_left _ _ _)
  rw [Budget.soft_scale, Budget.soft_unit]
  have : argLength (x, y) ≤ 2 * R + 2 := by
    simp only [argLength, length_intBits_len]; omega
  have h1 : 1 ≤ R := (one_le_len x).trans hx
  have : (argLength (x, y) : ℝ) ≤ 2 * R + 2 := by exact_mod_cast this
  have : (1 : ℝ) ≤ R := by exact_mod_cast h1
  push_cast; nlinarith

theorem time_le_mul (x y : ℤ) {R : ℕ} (hx : len x ≤ R) (hy : len y ≤ R) :
    ((9 * argLength (x, y) + 4 + mulTime (argLength (x, y)) : ℕ) : ℝ) ≤
      opBudget.soft (2 * R + 2) := by
  have ha : argLength (x, y) ≤ 2 * R + 2 := by
    simp only [argLength, length_intBits_len]; omega
  have h1 : 1 ≤ R := (one_le_len x).trans hx
  have hm := (mulTime_spec (argLength (x, y))).1.trans (mulBudget.soft_mono ha)
  refine le_trans ?_ (Budget.soft_add_le _ _ _)
  rw [Budget.soft_scale, Budget.soft_unit]
  have : (argLength (x, y) : ℝ) ≤ 2 * R + 2 := by exact_mod_cast ha
  have : (1 : ℝ) ≤ R := by exact_mod_cast h1
  push_cast; nlinarith

theorem time_le_linear {t R : ℕ} (h : t ≤ 200 * R + 200) (_hR : 1 ≤ R) :
    (t : ℝ) ≤ opBudget.soft (2 * R + 2) := by
  refine le_trans ?_ (Budget.soft_le_join_left _ _ _)
  rw [Budget.soft_scale, Budget.soft_unit]
  have : (t : ℝ) ≤ 200 * R + 200 := by exact_mod_cast h
  push_cast; nlinarith

/-- Compilation preserves the earlier registers, returns the value, and costs at most
`nodes` instructions of operand length `2 coef (S+1) + 2`. -/
def Spec (e : Expr) (vs : List ℤ) (S : ℕ) : Prop :=
  Wf vs.length (e.ops vs.length).1 ∧
  (e.ops vs.length).2 < (run vs (e.ops vs.length).1).length ∧
  get (run vs (e.ops vs.length).1) (e.ops vs.length).2 = e.val vs ∧
  (e.Small vs S →
    (progTime vs (e.ops vs.length).1 : ℝ) ≤ e.nodes * opBudget.soft (2 * (e.coef * (S + 1)) + 2))

theorem progTime_single (vs : List ℤ) (o : Op) : progTime vs [o] = o.time vs := by
  simp [progTime]

theorem soft_le_coef {a c S : ℕ} (h : a ≤ c) :
    opBudget.soft (2 * (a * (S + 1)) + 2) ≤ opBudget.soft (2 * (c * (S + 1)) + 2) :=
  opBudget.soft_mono (by nlinarith)

/-- A binary node. `mk` is the instruction, `f` its value, the time is bounded by `htime`. -/
theorem spec_bin {a b : Expr} {vs : List ℤ} {S : ℕ} (mk : ℕ → ℕ → Op) (f : ℤ → ℤ → ℤ)
    (c : ℕ) (hc : coef a + coef b ≤ c)
    (hwf : ∀ i j n, vs.length ≤ n → i < n → j < n → (mk i j).Wf n)
    (hev : ∀ out i j, (mk i j).eval (vs ++ out) = f (get (vs ++ out) i) (get (vs ++ out) j))
    (htime : ∀ ws i j R, 1 ≤ R → len (get ws i) ≤ R → len (get ws j) ≤ R →
      ((mk i j).time ws : ℝ) ≤ opBudget.soft (2 * R + 2))
    (_hva : a.Vars vs.length) (hvb : b.Vars vs.length)
    (sa : Spec a vs S) (sb : ∀ ws : List ℤ, b.Vars ws.length → Spec b ws S)
    (A B : List Op × ℕ) (hA : a.ops vs.length = A) (hB : b.ops (vs.length + A.1.length) = B) :
    Wf vs.length (A.1 ++ B.1 ++ [mk A.2 B.2]) ∧
    vs.length + A.1.length + B.1.length < (run vs (A.1 ++ B.1 ++ [mk A.2 B.2])).length ∧
    get (run vs (A.1 ++ B.1 ++ [mk A.2 B.2])) (vs.length + A.1.length + B.1.length) =
      f (a.val vs) (b.val vs) ∧
    (a.Small vs S → b.Small vs S →
      (progTime vs (A.1 ++ B.1 ++ [mk A.2 B.2]) : ℝ) ≤
        (a.nodes + b.nodes + 1) * opBudget.soft (2 * (c * (S + 1)) + 2)) := by
  obtain ⟨wa, la, va, ta⟩ := sa
  rw [hA] at wa la va ta
  obtain ⟨out, ho⟩ := run_prefix vs A.1
  obtain ⟨ws, hws⟩ : ∃ ws, run vs A.1 = ws := ⟨_, rfl⟩
  rw [hws] at ho la va
  have hlen : ws.length = vs.length + A.1.length := by rw [← hws, length_run]
  have hvb' : b.Vars ws.length := vars_mono (by omega) b hvb
  obtain ⟨wb, lb, vb, tb⟩ := sb ws hvb'
  rw [hlen, hB] at wb lb vb tb
  obtain ⟨out2, ho2⟩ := run_prefix ws B.1
  obtain ⟨xs, hxs⟩ : ∃ xs, run ws B.1 = xs := ⟨_, rfl⟩
  rw [hxs] at ho2 lb vb
  have hlen2 : xs.length = vs.length + A.1.length + B.1.length := by
    rw [← hxs, length_run, hlen]
  have va' : get xs A.2 = a.val vs := by rw [ho2, get_append la, va]
  have vb' : get xs B.2 = b.val vs := by rw [vb, ho, val_append _ b hvb]
  have hrun : run vs (A.1 ++ B.1 ++ [mk A.2 B.2]) = xs ++ [(mk A.2 B.2).eval xs] := by
    simp only [run_append, run, hws, hxs]
  have hx : xs = vs ++ (out ++ out2) := by rw [ho2, ho, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine wf_append (wf_append wa wb) ?_
    simp only [List.length_append, ← Nat.add_assoc]
    exact ⟨hwf _ _ _ (by omega) (by omega) (by omega), trivial⟩
  · rw [hrun, List.length_append, hlen2]; simp
  · rw [hrun, ← hlen2, get_append_right, hx, hev, ← hx, va', vb']
  · intro sma smb
    have smb' : b.Small ws S := by rw [ho]; exact (small_append out b hvb).mpr smb
    have hA' := ta sma
    have hB' := tb smb'
    have hR : 1 ≤ c * (S + 1) := by
      have := one_le_coef a; nlinarith
    have hop := htime xs A.2 B.2 (c * (S + 1)) hR
      (by rw [va']; exact (len_val a sma).trans (by nlinarith))
      (by rw [vb']; exact (len_val b smb).trans (by nlinarith))
    have e1 : progTime vs (A.1 ++ B.1 ++ [mk A.2 B.2]) =
        progTime vs A.1 + progTime ws B.1 + (mk A.2 B.2).time xs := by
      simp only [progTime_append, progTime_single, hws, hxs, run_append]
    rw [e1]
    push_cast
    have s1 := soft_le_coef (S := S) (show coef a ≤ c by omega)
    have s2 := soft_le_coef (S := S) (show coef b ≤ c by omega)
    have n1 : (0 : ℝ) ≤ a.nodes := Nat.cast_nonneg _
    have n2 : (0 : ℝ) ≤ b.nodes := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left s1 n1, mul_le_mul_of_nonneg_left s2 n2]

theorem spec : ∀ (e : Expr) (vs : List ℤ) (S : ℕ), e.Vars vs.length → Spec e vs S
  | var i, vs, S, h => ⟨trivial, h, rfl, fun _ => by simp [ops, progTime, nodes]⟩
  | const z, vs, S, _ => by
    refine ⟨⟨trivial, trivial⟩, by simp [ops, run], by simp [ops, run, get, val, Op.eval], fun _ => ?_⟩
    simp only [ops, progTime_single, Op.time, nodes, Nat.cast_one, one_mul]
    rw [length_intBits_len]
    refine time_le_linear (R := len z * (S + 1)) ?_ ?_
    · nlinarith
    · have := one_le_len z; nlinarith
  | add a b, vs, S, h => by
    have r := spec_bin (a := a) (b := b) (S := S) Op.add (· + ·) (coef (add a b)) le_rfl
      (fun _ _ _ _ hi hj => ⟨hi, hj⟩) (fun _ _ _ => rfl)
      (fun ws i j R hR hi hj => time_le_add _ _ hi hj) h.1 h.2 (spec a vs S h.1)
      (fun ws hw => spec b ws S hw) _ _ rfl rfl
    refine ⟨r.1, r.2.1, r.2.2.1, fun hs => ?_⟩
    have := r.2.2.2 hs.1 hs.2
    simp only [nodes]; push_cast; exact this
  | sub a b, vs, S, h => by
    have r := spec_bin (a := a) (b := b) (S := S) Op.sub (· - ·) (coef (sub a b)) le_rfl
      (fun _ _ _ _ hi hj => ⟨hi, hj⟩) (fun _ _ _ => rfl)
      (fun ws i j R hR hi hj => time_le_add _ _ hi hj) h.1 h.2 (spec a vs S h.1)
      (fun ws hw => spec b ws S hw) _ _ rfl rfl
    refine ⟨r.1, r.2.1, r.2.2.1, fun hs => ?_⟩
    have := r.2.2.2 hs.1 hs.2
    simp only [nodes]; push_cast; exact this
  | mul a b, vs, S, h => by
    have r := spec_bin (a := a) (b := b) (S := S) Op.mul (· * ·) (coef (mul a b)) le_rfl
      (fun _ _ _ _ hi hj => ⟨hi, hj⟩) (fun _ _ _ => rfl)
      (fun ws i j R hR hi hj => time_le_mul _ _ hi hj) h.1 h.2 (spec a vs S h.1)
      (fun ws hw => spec b ws S hw) _ _ rfl rfl
    refine ⟨r.1, r.2.1, r.2.2.1, fun hs => ?_⟩
    have := r.2.2.2 hs.1 hs.2
    simp only [nodes]; push_cast; exact this
  | gap a b, vs, S, h => by
    have r := spec_bin (a := a) (b := b) (S := S) Op.gap (fun x y => 2 ^ (len x - len y))
      (coef (gap a b)) le_rfl
      (fun _ _ _ _ hi hj => ⟨hi, hj⟩) (fun _ _ _ => rfl)
      (fun ws i j R hR hi hj => time_le_linear (by simp only [Op.time]; omega) hR)
      h.1 h.2 (spec a vs S h.1) (fun ws hw => spec b ws S hw) _ _ rfl rfl
    refine ⟨r.1, r.2.1, r.2.2.1, fun hs => ?_⟩
    have := r.2.2.2 hs.1 hs.2
    simp only [nodes]; push_cast; exact this
  | half a, vs, S, h => by
    obtain ⟨wa, la, va, ta⟩ := spec a vs S h
    obtain ⟨A, hA⟩ : ∃ A, a.ops vs.length = A := ⟨_, rfl⟩
    rw [hA] at wa la va ta
    obtain ⟨ws, hws⟩ : ∃ ws, run vs A.1 = ws := ⟨_, rfl⟩
    rw [hws] at la va
    have hlen : ws.length = vs.length + A.1.length := by rw [← hws, length_run]
    have hp : (half a).ops vs.length = (A.1 ++ [.half A.2], vs.length + A.1.length) := by
      simp only [ops, hA]
    have hrun : run vs (A.1 ++ [.half A.2]) = ws ++ [(Op.half A.2).eval ws] := by
      simp only [run_append, run, hws]
    unfold Spec
    rw [hp]
    refine ⟨wf_append wa ⟨by rw [← hlen]; exact la, trivial⟩, ?_, ?_, fun sm => ?_⟩
    · rw [hrun]; simp [hlen]
    · rw [hrun, ← hlen, get_append_right]; simp [Op.eval, va, val]
    · simp only [progTime_append, progTime_single, Op.time, nodes, hws]
      have hR : 1 ≤ coef a * (S + 1) := by have := one_le_coef a; nlinarith
      have hop := time_le_linear (t := 40 * len (get ws A.2) + 40) (R := coef a * (S + 1))
        (by rw [va]; have := len_val a sm; omega) hR
      have := ta sm
      push_cast at hop ⊢
      simp only [coef]
      linarith
  | sel k a b, vs, S, h => by
    obtain ⟨wk, lk, vk, tk⟩ := spec k vs S h.1
    obtain ⟨K, hK⟩ : ∃ K, k.ops vs.length = K := ⟨_, rfl⟩
    rw [hK] at wk lk vk tk
    obtain ⟨o1, ho1⟩ := run_prefix vs K.1
    obtain ⟨ws, hws⟩ : ∃ ws, run vs K.1 = ws := ⟨_, rfl⟩
    rw [hws] at ho1 lk vk
    have hl1 : ws.length = vs.length + K.1.length := by rw [← hws, length_run]
    have hva : a.Vars ws.length := vars_mono (by omega) a h.2.1
    have hvb : b.Vars ws.length := vars_mono (by omega) b h.2.2
    obtain ⟨A, hA⟩ : ∃ A, a.ops (vs.length + K.1.length) = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, b.ops (vs.length + K.1.length + A.1.length) = B := ⟨_, rfl⟩
    have r := spec_bin (a := a) (b := b) (vs := ws) (S := S) (Op.sel K.2)
      (fun x y => if k.val vs < 0 then x else y) (coef a + coef b) le_rfl
      (fun _ _ _ hn hi hj => ⟨by omega, hi, hj⟩)
      (fun out i j => by
        simp only [Op.eval]
        rw [get_append lk, vk])
      (fun xs i j R hR hi hj => time_le_linear (by simp only [Op.time]; omega) hR)
      hva hvb (spec a ws S hva) (fun ws hw => spec b ws S hw) A B (by rw [hl1, hA])
      (by rw [hl1, hB])
    rw [hl1] at r
    obtain ⟨rw', rl, rv, rt⟩ := r
    have hp : (sel k a b).ops vs.length =
        (K.1 ++ (A.1 ++ B.1 ++ [Op.sel K.2 A.2 B.2]),
          vs.length + K.1.length + A.1.length + B.1.length) := by
      simp only [ops, List.append_assoc, hK, hA, hB]
    unfold Spec
    rw [hp]
    have ea : a.val ws = a.val vs := by rw [ho1, val_append _ a h.2.1]
    have eb : b.val ws = b.val vs := by rw [ho1, val_append _ b h.2.2]
    refine ⟨wf_append wk rw', ?_, ?_, fun sm => ?_⟩
    · rw [run_append, hws]; exact rl
    · rw [run_append, hws, rv, ea, eb]; rfl
    · have sma : a.Small ws S := by rw [ho1]; exact (small_append o1 a h.2.1).mpr sm.2.1
      have smb : b.Small ws S := by rw [ho1]; exact (small_append o1 b h.2.2).mpr sm.2.2
      have t2 := rt sma smb
      have t1 := tk sm.1
      rw [progTime_append, hws]
      push_cast
      simp only [nodes, coef]
      have s1 := soft_le_coef (S := S) (show coef k ≤ coef k + coef a + coef b by omega)
      have s2 := soft_le_coef (S := S) (show coef a + coef b ≤ coef k + coef a + coef b by omega)
      have n1 : (0 : ℝ) ≤ k.nodes := Nat.cast_nonneg _
      have n2 : (0 : ℝ) ≤ a.nodes + b.nodes + 1 := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left s1 n1, mul_le_mul_of_nonneg_left s2 n2]

theorem small_of {vs : List ℤ} {S : ℕ} (hS : ∀ i < vs.length, len (get vs i) ≤ S) (e : Expr)
    (h : e.Vars vs.length) : e.Small vs S := by
  induction e with
  | var i => exact hS i h
  | const _ => trivial
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | gap a b iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | sel k a b ihk iha ihb => exact ⟨ihk h.1, iha h.2.1, ihb h.2.2⟩
  | half a iha => exact iha h

end Expr

/-! ## Several outputs -/

/-- Instructions for a list of expressions and the registers of their values. -/
def opsAll : List Expr → ℕ → List Op × List ℕ
  | [], _ => ([], [])
  | e :: es, n =>
    let E := e.ops n
    let R := opsAll es (n + E.1.length)
    (E.1 ++ R.1, E.2 :: R.2)

theorem opsAll_spec (S : ℕ) : ∀ (es : List Expr) (vs : List ℤ), (∀ e ∈ es, e.Vars vs.length) →
    Wf vs.length (opsAll es vs.length).1 ∧
    (opsAll es vs.length).2.map (get (run vs (opsAll es vs.length).1)) = es.map (Expr.val vs) ∧
    ((∀ e ∈ es, e.Small vs S) →
      (progTime vs (opsAll es vs.length).1 : ℝ) ≤
        ((es.map Expr.nodes).sum : ℕ) *
          Expr.opBudget.soft (2 * ((es.map Expr.coef).sum * (S + 1)) + 2))
  | [], vs, _ => ⟨trivial, rfl, fun _ => by simp [opsAll, progTime]⟩
  | e :: es, vs, h => by
    have he := h e (by simp)
    obtain ⟨we, le, ve, te⟩ := Expr.spec e vs S he
    obtain ⟨E, hE⟩ : ∃ E, e.ops vs.length = E := ⟨_, rfl⟩
    rw [hE] at we le ve te
    obtain ⟨o1, ho1⟩ := run_prefix vs E.1
    obtain ⟨ws, hws⟩ : ∃ ws, run vs E.1 = ws := ⟨_, rfl⟩
    rw [hws] at ho1 le ve
    have hl : ws.length = vs.length + E.1.length := by rw [← hws, length_run]
    have hes : ∀ x ∈ es, x.Vars ws.length := fun x hx =>
      Expr.vars_mono (by omega) x (h x (by simp [hx]))
    obtain ⟨wr, vr, tr⟩ := opsAll_spec S es ws hes
    rw [hl] at wr vr tr
    obtain ⟨R, hR⟩ : ∃ R, opsAll es (vs.length + E.1.length) = R := ⟨_, rfl⟩
    rw [hR] at wr vr tr
    have hp : opsAll (e :: es) vs.length = (E.1 ++ R.1, E.2 :: R.2) := by
      simp only [opsAll, hE, hR]
    obtain ⟨o2, ho2⟩ := run_prefix ws R.1
    rw [hp, run_append, hws]
    refine ⟨wf_append we wr, ?_, fun sm => ?_⟩
    · rw [List.map_cons, List.map_cons, vr, ho2, get_append le, ve, ho1]
      congr 1
      exact List.map_congr_left fun x hx => Expr.val_append _ x (h x (by simp [hx]))
    · have sm' : ∀ x ∈ es, x.Small ws S := fun x hx => by
        rw [ho1]; exact (Expr.small_append o1 x (h x (by simp [hx]))).mpr (sm x (by simp [hx]))
      have t1 := te (sm e (by simp))
      have t2 := tr sm'
      rw [progTime_append, hws]
      simp only [List.map_cons, List.sum_cons]
      have s1 := Expr.soft_le_coef (S := S)
        (show e.coef ≤ e.coef + (es.map Expr.coef).sum by omega)
      have s2 := Expr.soft_le_coef (S := S)
        (show (es.map Expr.coef).sum ≤ e.coef + (es.map Expr.coef).sum by omega)
      have n1 : (0 : ℝ) ≤ e.nodes := Nat.cast_nonneg _
      have n2 : (0 : ℝ) ≤ ((es.map Expr.nodes).sum : ℕ) := Nat.cast_nonneg _
      rw [Nat.cast_add, Nat.cast_add]
      nlinarith [mul_le_mul_of_nonneg_left s1 n1, mul_le_mul_of_nonneg_left s2 n2]

/-- A constant multiple of the length inside `soft` costs only a constant factor. -/
theorem soft_linear (B : Budget) (K C : ℕ) :
    ∃ D : Budget, ∀ n : ℕ, 1 ≤ n → (K : ℝ) * B.soft (C * n + 2) ≤ D.soft n := by
  have hB := B.positive
  set c : ℝ := C + 2 with hc
  have hc1 : (1 : ℝ) ≤ c := by rw [hc]; have : (0 : ℝ) ≤ C := Nat.cast_nonneg _; linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  refine ⟨⟨(K + 1) * B.factor * c * (Real.log c + 1) ^ B.degree,
    mul_pos (mul_pos (mul_pos (by positivity) hB) (by linarith)) (pow_pos (by linarith) _),
    B.degree⟩,
    fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := one_le_log hn
  have hle : ((C * n + 2 : ℕ) : ℝ) ≤ c * n := by rw [hc]; push_cast; nlinarith
  have hlog : Real.log (2 + ((C * n + 2 : ℕ) : ℝ)) ≤ (Real.log c + 1) * Real.log (2 + n) := by
    calc Real.log (2 + ((C * n + 2 : ℕ) : ℝ)) ≤ Real.log (c * (2 + n)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log c + Real.log (2 + n) := Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  have h0 : 0 ≤ Real.log (2 + ((C * n + 2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ ((C * n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have hK : (K : ℝ) ≤ K + 1 := by linarith
  calc (K : ℝ) * B.soft (C * n + 2)
      = K * (B.factor * ((C * n + 2 : ℕ) : ℝ) * Real.log (2 + ((C * n + 2 : ℕ) : ℝ)) ^ B.degree) :=
        rfl
    _ ≤ (K + 1) * (B.factor * (c * n) * ((Real.log c + 1) * Real.log (2 + n)) ^ B.degree) := by
        gcongr
    _ = _ := by unfold Budget.soft; rw [mul_pow]; ring

/-- The compiled program for fixed expressions, with inputs in registers `0, …, n-1`. -/
def program (es : List Expr) (n : ℕ) : Cmd := compile n (opsAll es n).1

def outputs (es : List Expr) (n : ℕ) : List ℕ := (opsAll es n).2

/-- Fixed expressions run in `soft` of the input length, with one budget for all inputs. -/
theorem program_spec (es : List Expr) (n : ℕ) (hv : ∀ e ∈ es, e.Vars n) :
    ∃ B : Budget, ∀ (vs : List ℤ) (S : ℕ), vs.length = n → 1 ≤ S →
      (∀ i < n, len (get vs i) ≤ S) →
      ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ B.soft S ∧
        Runs (program es n) (frame vs) T (frame (vs ++ out)) ∧
        (outputs es n).map (get (vs ++ out)) = es.map (Expr.val vs) ∧
        ∀ e ∈ es, len (e.val vs) ≤ e.coef * (S + 1) := by
  obtain ⟨D, hD⟩ := soft_linear Expr.opBudget (es.map Expr.nodes).sum
    (4 * (es.map Expr.coef).sum + 2)
  refine ⟨D, fun vs S hn hS hlen => ?_⟩
  subst hn
  obtain ⟨wf, vals, time⟩ := opsAll_spec S es vs hv
  obtain ⟨out, ho⟩ := run_prefix vs (opsAll es vs.length).1
  have sm : ∀ e ∈ es, e.Small vs S := fun e he => Expr.small_of hlen e (hv e he)
  refine ⟨progTime vs (opsAll es vs.length).1, out, ?_, ?_, ?_, ?_⟩
  · refine (time sm).trans ((mul_le_mul_of_nonneg_left (Expr.opBudget.soft_mono ?_)
      (Nat.cast_nonneg _)).trans (hD S hS))
    have := Nat.mul_le_mul_left (es.map Expr.coef).sum hS
    ring_nf; nlinarith
  · rw [← ho]; exact compile_runs vs _ wf
  · rw [outputs, ← ho]; exact vals
  · exact fun e he => Expr.len_val e (sm e he)

/-! ## One direction -/

section Width
variable {m : ℕ}

/-- The registers of the input: the counts of the mode. -/
def ys (y : Point m) : List ℤ := List.ofFn fun h => (y h : ℤ)

theorem length_ys (y : Point m) : (ys y).length = m := by simp [ys]

theorem get_ys (y : Point m) (h : Fin m) : get (ys y) h = y h := by simp [ys, get]

/-- Numerator and denominator of a fixed positive rational weight. -/
def num (w : RatWeights m) (h : Fin m) : ℕ := (w.val h).num.toNat

def den (w : RatWeights m) (h : Fin m) : ℕ := (w.val h).den

theorem num_pos (w : RatWeights m) (h : Fin m) : 0 < num w h := by
  have := Rat.num_pos.mpr (w.property h)
  unfold num; omega

theorem den_pos (w : RatWeights m) (h : Fin m) : 0 < den w h := (w.val h).den_pos

theorem weight_eq (w : RatWeights m) (h : Fin m) :
    w.toReal.val h = (num w h : ℝ) / den w h := by
  have := Rat.num_pos.mpr (w.property h)
  simp only [RatWeights.toReal, num, den]
  rw [Rat.cast_def]
  congr 1
  rw [show ((w.val h).num.toNat : ℝ) = (((w.val h).num.toNat : ℤ) : ℝ) by norm_cast,
    Int.toNat_of_nonneg this.le]

/-- `∏_{j<k} (y_h - j)`. -/
def descE (h : ℕ) : ℕ → Expr
  | 0 => .const 1
  | k + 1 => .mul (.add (.var h) (.const (-(k : ℤ)))) (descE h k)

/-- `∏_{j<k} (y_h + j + 1)`. -/
def ascE (h : ℕ) : ℕ → Expr
  | 0 => .const 1
  | k + 1 => .mul (.add (.var h) (.const ((k : ℤ) + 1))) (ascE h k)

theorem descE_val (vs : List ℤ) (h y : ℕ) (hy : get vs h = y) :
    ∀ k, (descE h k).val vs = (y.descFactorial k : ℤ)
  | 0 => by simp [descE, Expr.val]
  | k + 1 => by
    simp only [descE, Expr.val, descE_val vs h y hy k, hy, Nat.descFactorial_succ]
    by_cases hk : k ≤ y
    · push_cast [Nat.cast_sub hk]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp

theorem ascE_val (vs : List ℤ) (h y : ℕ) (hy : get vs h = y) :
    ∀ k, (ascE h k).val vs = ((y + 1).ascFactorial k : ℤ)
  | 0 => by simp [ascE, Expr.val]
  | k + 1 => by
    simp only [ascE, Expr.val, ascE_val vs h y hy k, hy, Nat.ascFactorial_succ]
    push_cast; ring

theorem descE_vars {n h : ℕ} (hh : h < n) : ∀ k, (descE h k).Vars n
  | 0 => trivial
  | k + 1 => ⟨⟨hh, trivial⟩, descE_vars hh k⟩

theorem ascE_vars {n h : ℕ} (hh : h < n) : ∀ k, (ascE h k).Vars n
  | 0 => trivial
  | k + 1 => ⟨⟨hh, trivial⟩, ascE_vars hh k⟩

/-- Fixed factor of `q(y+g)/q(y)` in cell h, numerator and denominator. -/
def numN (w : RatWeights m) (g : Move m) (y : Point m) (h : Fin m) : ℕ :=
  if 0 ≤ g h then num w h ^ (g h).natAbs
  else den w h ^ (g h).natAbs * (y h).descFactorial (g h).natAbs

def denN (w : RatWeights m) (g : Move m) (y : Point m) (h : Fin m) : ℕ :=
  if 0 ≤ g h then den w h ^ (g h).natAbs * (y h + 1).ascFactorial (g h).natAbs
  else num w h ^ (g h).natAbs

def numE (w : RatWeights m) (g : Move m) (h : Fin m) : Expr :=
  if 0 ≤ g h then .const ((num w h : ℤ) ^ (g h).natAbs)
  else .mul (.const ((den w h : ℤ) ^ (g h).natAbs)) (descE h (g h).natAbs)

def denE (w : RatWeights m) (g : Move m) (h : Fin m) : Expr :=
  if 0 ≤ g h then .mul (.const ((den w h : ℤ) ^ (g h).natAbs)) (ascE h (g h).natAbs)
  else .const ((num w h : ℤ) ^ (g h).natAbs)

theorem numE_val (w : RatWeights m) (g : Move m) (y : Point m) (h : Fin m) :
    (numE w g h).val (ys y) = (numN w g y h : ℤ) := by
  unfold numE numN
  split
  · simp [Expr.val]
  · simp [Expr.val, descE_val (ys y) h (y h) (get_ys y h)]

theorem denE_val (w : RatWeights m) (g : Move m) (y : Point m) (h : Fin m) :
    (denE w g h).val (ys y) = (denN w g y h : ℤ) := by
  unfold denE denN
  split
  · simp [Expr.val, ascE_val (ys y) h (y h) (get_ys y h)]
  · simp [Expr.val]

theorem numE_vars (w : RatWeights m) (g : Move m) (h : Fin m) : (numE w g h).Vars m := by
  unfold numE; split
  · trivial
  · exact ⟨trivial, descE_vars h.isLt _⟩

theorem denE_vars (w : RatWeights m) (g : Move m) (h : Fin m) : (denE w g h).Vars m := by
  unfold denE; split
  · exact ⟨trivial, ascE_vars h.isLt _⟩
  · trivial

def prodE : List Expr → Expr
  | [] => .const 1
  | e :: es => .mul e (prodE es)

theorem prodE_val (vs : List ℤ) : ∀ es : List Expr, (prodE es).val vs = (es.map (Expr.val vs)).prod
  | [] => rfl
  | e :: es => by simp [prodE, Expr.val, prodE_val vs es]

theorem prodE_vars {n : ℕ} : ∀ {es : List Expr}, (∀ e ∈ es, e.Vars n) → (prodE es).Vars n
  | [], _ => trivial
  | e :: _, h => ⟨h e (by simp), prodE_vars fun x hx => h x (by simp [hx])⟩

def numP (w : RatWeights m) (g : Move m) (y : Point m) : ℕ := ∏ h, numN w g y h

def denQ (w : RatWeights m) (g : Move m) (y : Point m) : ℕ := ∏ h, denN w g y h

def numPE (w : RatWeights m) (g : Move m) : Expr := prodE (List.ofFn (numE w g))

def denQE (w : RatWeights m) (g : Move m) : Expr := prodE (List.ofFn (denE w g))

theorem numPE_val (w : RatWeights m) (g : Move m) (y : Point m) :
    (numPE w g).val (ys y) = (numP w g y : ℤ) := by
  rw [numPE, prodE_val, List.map_ofFn, List.prod_ofFn, numP, Nat.cast_prod]
  exact Finset.prod_congr rfl fun h _ => numE_val w g y h

theorem denQE_val (w : RatWeights m) (g : Move m) (y : Point m) :
    (denQE w g).val (ys y) = (denQ w g y : ℤ) := by
  rw [denQE, prodE_val, List.map_ofFn, List.prod_ofFn, denQ, Nat.cast_prod]
  exact Finset.prod_congr rfl fun h _ => denE_val w g y h

theorem denQ_pos (w : RatWeights m) (g : Move m) (y : Point m) : 0 < denQ w g y := by
  refine Finset.prod_pos fun h _ => ?_
  unfold denN; split
  · exact Nat.mul_pos (pow_pos (den_pos w h) _) (Nat.ascFactorial_pos _ _)
  · exact pow_pos (num_pos w h) _

/-- One cell of the factorial quotient. -/
theorem cell_ratio {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℕ) (gh : ℤ)
    (hopen : 0 ≤ (y : ℤ) + gh) :
    ((a / c) ^ ((y : ℤ) + gh).toNat / (((y : ℤ) + gh).toNat.factorial : ℝ)) /
        ((a / c) ^ y / (y.factorial : ℝ)) =
      (if 0 ≤ gh then a ^ gh.natAbs else c ^ gh.natAbs * (y.descFactorial gh.natAbs : ℝ)) /
        (if 0 ≤ gh then c ^ gh.natAbs * ((y + 1).ascFactorial gh.natAbs : ℝ)
          else a ^ gh.natAbs) := by
  have hy : (0 : ℝ) < y.factorial := by exact_mod_cast Nat.factorial_pos y
  split
  · next hg =>
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hg
    rw [show ((y : ℤ) + (k : ℤ)).toNat = y + k by omega, Int.natAbs_natCast]
    have hf := Nat.factorial_mul_ascFactorial y k
    have hA : (0 : ℝ) < (y + 1).ascFactorial k := by exact_mod_cast Nat.ascFactorial_pos y k
    rw [← hf, Nat.cast_mul, pow_add]
    have hx : (0 : ℝ) < a / c := div_pos ha hc
    calc (a / c) ^ y * (a / c) ^ k / ((y.factorial : ℝ) * ((y + 1).ascFactorial k : ℝ)) /
          ((a / c) ^ y / (y.factorial : ℝ)) = (a / c) ^ k / ((y + 1).ascFactorial k : ℝ) := by
          field_simp
      _ = _ := by rw [div_pow, div_div]
  · next hg =>
    obtain ⟨k, hk⟩ : ∃ k : ℕ, gh = -(k : ℤ) := ⟨gh.natAbs, by omega⟩
    subst hk
    have hky : k ≤ y := by omega
    rw [show ((y : ℤ) + -(k : ℤ)).toNat = y - k by omega, Int.natAbs_neg, Int.natAbs_natCast]
    have hf := Nat.factorial_mul_descFactorial hky
    have hz : (0 : ℝ) < (y - k).factorial := by exact_mod_cast Nat.factorial_pos _
    have hp : (a / c) ^ y = (a / c) ^ (y - k) * (a / c) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hky]
    rw [hp, ← hf, Nat.cast_mul]
    have hx : (0 : ℝ) < a / c := div_pos ha hc
    have hD : (0 : ℝ) < y.descFactorial k := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
        rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
    calc (a / c) ^ (y - k) / ((y - k).factorial : ℝ) /
          ((a / c) ^ (y - k) * (a / c) ^ k / (((y - k).factorial : ℝ) * (y.descFactorial k : ℝ)))
          = (y.descFactorial k : ℝ) / (a / c) ^ k := by field_simp
      _ = _ := by rw [div_pow]; field_simp

/-- Chapter 9.13: `ρ = q(y+g)/q(y)` is the quotient of two fixed integer products. -/
theorem rho_eq (w : RatWeights m) (y : Point m) (g : Move m) :
    Ray.rho w.toReal y g = (numP w g y : ℝ) / denQ w g y := by
  unfold Ray.rho Ray.mass ratio
  split
  · next hop =>
    rw [q, q, ← Finset.prod_div_distrib, numP, denQ, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun h _ => ?_
    have ho := hop h
    simp only [Ray.step, Nat.cast_one, one_mul] at ho ⊢
    rw [weight_eq w h, cell_ratio (by exact_mod_cast num_pos w h) (by exact_mod_cast den_pos w h)
      (y h) (g h) ho]
    unfold numN denN
    split <;> push_cast <;> rfl
  · next hop =>
    simp only [not_forall, not_le] at hop
    obtain ⟨h, hh⟩ := hop
    simp only [Ray.step, Nat.cast_one, one_mul] at hh
    have hz : numP w g y = 0 := by
      refine Finset.prod_eq_zero (i := h) (Finset.mem_univ _) ?_
      unfold numN
      rw [ite_eq_right (by omega), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), mul_zero]
    rw [hz]; simp

theorem num_le_den (w : RatWeights m) (y : Point m) (g : Move m)
    (hr : Ray.rho w.toReal y g ≤ 1) : numP w g y ≤ denQ w g y := by
  rw [rho_eq, div_le_one (by exact_mod_cast denQ_pos w g y)] at hr
  exact_mod_cast hr

/-! ### The leading bit of M -/

def minE : List ℕ → Expr
  | [] => .const 0
  | [h] => .var h
  | h :: h' :: t => .sel (.sub (.var h) (minE (h' :: t))) (.var h) (minE (h' :: t))

theorem minE_spec (vs : List ℤ) : ∀ hs : List ℕ, hs ≠ [] →
    (∃ h ∈ hs, (minE hs).val vs = get vs h) ∧ ∀ h ∈ hs, (minE hs).val vs ≤ get vs h
  | [], h => absurd rfl h
  | [h], _ => ⟨⟨h, by simp, rfl⟩, by simp [minE, Expr.val]⟩
  | h :: h' :: t, _ => by
    obtain ⟨⟨k, hk, ek⟩, hle⟩ := minE_spec vs (h' :: t) (by simp)
    simp only [minE, Expr.val]
    by_cases hlt : get vs h - (minE (h' :: t)).val vs < 0
    · simp only [hlt, ite_true]
      refine ⟨⟨h, by simp, rfl⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · have := hle x hx; omega
    · simp only [hlt, ite_false]
      refine ⟨⟨k, List.mem_cons_of_mem _ hk, ek⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hle x hx

theorem minE_vars {n : ℕ} : ∀ {hs : List ℕ}, (∀ h ∈ hs, h < n) → (minE hs).Vars n
  | [], _ => trivial
  | [h], hh => hh h (by simp)
  | h :: h' :: t, hh =>
    have ih := minE_vars (hs := h' :: t) fun x hx => hh x (by simp [hx])
    ⟨⟨hh h (by simp), ih⟩, hh h (by simp), ih⟩

/-- The changing cells of g. -/
def cells (g : Move m) : List ℕ := ((List.finRange m).filter fun h => g h ≠ 0).map Fin.val

theorem mem_cells {g : Move m} {x : ℕ} : x ∈ cells g ↔ ∃ h : Fin m, g h ≠ 0 ∧ h.val = x := by
  simp [cells]

theorem minE_count (y : Point m) {g : Move m} (hg : g ≠ 0) :
    (minE (cells g)).val (ys y) + 1 = (Ray.minCount y g : ℤ) := by
  obtain ⟨h0, h0g⟩ := Function.ne_iff.mp hg
  have hne : cells g ≠ [] := List.ne_nil_of_mem (mem_cells.mpr ⟨h0, h0g, rfl⟩)
  obtain ⟨⟨x, hx, ex⟩, hle⟩ := minE_spec (ys y) (cells g) hne
  obtain ⟨hx', hgx, rfl⟩ := mem_cells.mp hx
  rw [get_ys] at ex
  obtain ⟨h1, hg1, e1⟩ := Ray.minCount_mem y hg
  have a1 := hle h1 (mem_cells.mpr ⟨h1, hg1, rfl⟩)
  rw [get_ys] at a1
  have a2 := Ray.minCount_le (y := y) hgx
  omega

theorem log_eq_size {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n = n.size - 1 := by
  have hs := Nat.size_pos.mpr hn
  rw [Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)]
  refine ⟨Nat.lt_size.mp (by omega), ?_⟩
  rw [Nat.sub_add_cancel hs]
  exact Nat.lt_size_self n

theorem len_natCast {n : ℕ} (hn : 1 ≤ n) : len (n : ℤ) = n.size := by
  rw [len, Int.natAbs_natCast]
  exact max_eq_right (Nat.size_pos.mpr hn)

/-! ### Rounding to a power of two by one comparison -/

theorem two_pow_size_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (n.size - 1) ≤ n :=
  Nat.lt_size.mp (by have := Nat.size_pos.mpr hn; omega)

/-- Chapter 11.2: with `e = bits D - bits N`, the least `k` with `D ≤ 2^k N` is `e` or `e+1`,
decided by the single comparison of `D` with `2^e N`, equality included. -/
theorem scale_eq {N D s : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D) (hs : ∀ k, s ≤ k ↔ D ≤ 2 ^ k * N) :
    s = if D ≤ 2 ^ (D.size - N.size) * N then D.size - N.size else D.size - N.size + 1 := by
  set e := D.size - N.size
  have hNs := Nat.size_pos.mpr hN
  have up : D ≤ 2 ^ (e + 1) * N := by
    have h1 := Nat.lt_size_self D
    have h2 := two_pow_size_le hN
    calc D ≤ 2 ^ D.size := h1.le
      _ ≤ 2 ^ (e + 1 + (N.size - 1)) := Nat.pow_le_pow_right two_pos (by omega)
      _ = 2 ^ (e + 1) * 2 ^ (N.size - 1) := pow_add _ _ _
      _ ≤ 2 ^ (e + 1) * N := Nat.mul_le_mul_left _ h2
  split
  · next hle =>
    refine le_antisymm ((hs e).mpr hle) ?_
    rcases Nat.eq_zero_or_pos e with he | he
    · omega
    by_contra hlt
    have h := (hs (e - 1)).mp (by omega)
    have h1 := Nat.lt_size_self N
    have h2 := two_pow_size_le hD
    have : 2 ^ (e - 1) * N < 2 ^ (e - 1) * 2 ^ N.size :=
      Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
    rw [← pow_add, show e - 1 + N.size = D.size - 1 by omega] at this
    omega
  · next hle =>
    refine le_antisymm ((hs (e + 1)).mpr up) ?_
    by_contra hlt
    exact hle ((hs e).mp (by omega))

/-! ### The width expression -/

/-- Chapter 11.1–11.2 for the direction g: `D₀ s` with `s` from `ρ`, `T` and one comparison. -/
def widthE (w : RatWeights m) (g : Move m) (G : ℕ) : Expr :=
  let M := Expr.add (minE (cells g)) (.const 1)
  let T := Expr.half M
  let P := numPE w g
  let Q := denQE w g
  let N := Expr.add (.mul T (.sub Q P)) Q
  let D := Expr.mul T Q
  let E := Expr.gap D N
  .sel (.sub (.mul E N) D) (.mul (.const (2 * 2 ^ Ray.multExp G)) E)
    (.mul (.const (2 ^ Ray.multExp G)) E)

theorem widthE_vars (w : RatWeights m) (g : Move m) (G : ℕ) : (widthE w g G).Vars m := by
  have hM : (minE (cells g)).Vars m := minE_vars fun x hx => by
    obtain ⟨h, _, rfl⟩ := mem_cells.mp hx; exact h.isLt
  have hP : (numPE w g).Vars m :=
    prodE_vars fun e he => by
      obtain ⟨h, rfl⟩ := List.mem_ofFn.mp he; exact numE_vars w g h
  have hQ : (denQE w g).Vars m :=
    prodE_vars fun e he => by
      obtain ⟨h, rfl⟩ := List.mem_ofFn.mp he; exact denE_vars w g h
  simp only [widthE, Expr.Vars, hM, hP, hQ, and_self]

/-- The drop `u = 1 - ρ + 1/T` is `N/D` with `N = T(Q-P)+Q` and `D = TQ`. -/
theorem scale_iff (w : RatWeights m) (y : Point m) (g : Move m)
    (hr : Ray.rho w.toReal y g ≤ 1) (k : ℕ) :
    Ray.scaleExp w.toReal y g ≤ k ↔
      2 ^ Ray.timeExp y g * denQ w g y ≤
        2 ^ k * (2 ^ Ray.timeExp y g * (denQ w g y - numP w g y) + denQ w g y) := by
  rw [Ray.scaleExp_le_iff hr, Ray.drop, rho_eq]
  have hPQ := num_le_den w y g hr
  have hQ : (0 : ℝ) < denQ w g y := by exact_mod_cast denQ_pos w g y
  set t := Ray.timeExp y g
  have hT : (0 : ℝ) < 2 ^ t := by positivity
  have he : (1 : ℝ) - numP w g y / denQ w g y + 1 / 2 ^ t =
      (2 ^ t * ((denQ w g y : ℝ) - numP w g y) + denQ w g y) / (2 ^ t * denQ w g y) := by
    field_simp
  rw [he, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  constructor
  · intro h
    have : ((2 ^ t * denQ w g y : ℕ) : ℝ) ≤
        ((2 ^ k * (2 ^ t * (denQ w g y - numP w g y) + denQ w g y) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hPQ]; exact h
    exact_mod_cast this
  · intro h
    have : ((2 ^ t * denQ w g y : ℕ) : ℝ) ≤
        ((2 ^ k * (2 ^ t * (denQ w g y - numP w g y) + denQ w g y) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub hPQ] at this; exact this

/-- Proposition 11.1, computation: the expression returns the width `D₀ s` of ticket 21. -/
theorem widthE_val (w : RatWeights m) {g : Move m} (G : ℕ) (y : Point m) (hg : g ≠ 0)
    (hr : Ray.rho w.toReal y g ≤ 1) :
    (widthE w g G).val (ys y) = 2 ^ Ray.widthExp w.toReal y g G := by
  have hM := minE_count y hg
  have hM1 := Ray.minCount_pos y hg
  set t := Ray.timeExp y g with ht
  have hT : (2 : ℤ) ^ ((len ((minE (cells g)).val (ys y) + 1) - 1) / 2) = 2 ^ t := by
    rw [hM, len_natCast hM1, ht, Ray.timeExp, log_eq_size hM1]
  simp only [widthE, Expr.val, numPE_val, denQE_val]
  rw [hT]
  set P := numP w g y
  set Q := denQ w g y
  have hPQ : P ≤ Q := num_le_den w y g hr
  have hQ : 0 < Q := denQ_pos w g y
  set Nn := 2 ^ t * (Q - P) + Q with hNn
  set Dn := 2 ^ t * Q with hDn
  have hN1 : 1 ≤ Nn := by omega
  have hD1 : 1 ≤ Dn := Nat.mul_pos (Nat.two_pow_pos _) hQ
  have hs := scale_eq hN1 hD1 (scale_iff w y g hr)
  have eN : (2 : ℤ) ^ t * ((Q : ℤ) - P) + Q = (Nn : ℤ) := by
    rw [hNn]; push_cast [Nat.cast_sub hPQ]; ring
  have eD : (2 : ℤ) ^ t * Q = (Dn : ℤ) := by rw [hDn]; push_cast; ring
  rw [eN, eD, len_natCast hN1, len_natCast hD1, Ray.widthExp, pow_add]
  rw [show Ray.scaleExp w.toReal y g = _ from hs]
  set e := Dn.size - Nn.size
  by_cases hc : Dn ≤ 2 ^ e * Nn
  · have h' : ¬ ((2 : ℤ) ^ e * Nn - Dn < 0) := by
      have : ((Dn : ℕ) : ℤ) ≤ ((2 ^ e * Nn : ℕ) : ℤ) := by exact_mod_cast hc
      push_cast at this; omega
    rw [ite_eq_left hc, ite_eq_right h']
  · rw [ite_eq_right hc, ite_eq_left (by
      have : ((2 ^ e * Nn : ℕ) : ℤ) < Dn := by exact_mod_cast (not_le.mp hc)
      push_cast at this; omega)]
    ring

end Width

/-! ## All widths and label weights of an encoded fan -/

section Table
variable {m : ℕ}

/-- Fixed data of one face: the composed generators `BU_j e_i`, one list per label. -/
abbrev Table (m : ℕ) := List (List (Move m))

variable {s : ℕ} {A : Model s m} {b : RHS s} {F : Face A b}

/-- The encoding of a fan. It depends on the generators only. -/
noncomputable def table (fan : Fan F) : Table m := List.ofFn fun j => List.ofFn fun i => fan.ray j i

/-- `V_j = ∏_i n_{ji}`. -/
def labelE (w : RatWeights m) (G : ℕ) (row : List (Move m)) : Expr :=
  prodE (row.map fun g => widthE w g G)

def sumE : List Expr → Expr
  | [] => .const 0
  | e :: es => .add e (sumE es)

theorem sumE_val (vs : List ℤ) : ∀ es : List Expr, (sumE es).val vs = (es.map (Expr.val vs)).sum
  | [] => rfl
  | e :: es => by simp [sumE, Expr.val, sumE_val vs es]

theorem sumE_vars {n : ℕ} : ∀ {es : List Expr}, (∀ e ∈ es, e.Vars n) → (sumE es).Vars n
  | [], _ => trivial
  | e :: _, h => ⟨h e (by simp), sumE_vars fun x hx => h x (by simp [hx])⟩

/-- `W = 2^d ∑_j V_j`. -/
def totalE (w : RatWeights m) (G d : ℕ) (tab : Table m) : Expr :=
  .mul (.const (2 ^ d)) (sumE (tab.map (labelE w G)))

/-- Outputs in order: every width `n_{ji}` row by row, every `V_j`, then `W`. -/
def exprs (w : RatWeights m) (G d : ℕ) (tab : Table m) : List Expr :=
  tab.flatten.map (fun g => widthE w g G) ++ tab.map (labelE w G) ++ [totalE w G d tab]

/-- The fixed program for one encoded face. The counts of the mode are in registers
`0, …, m-1`; `widthOutputs` lists the registers of the results. -/
def widthProgram (w : RatWeights m) (G d : ℕ) (tab : Table m) : Cmd := program (exprs w G d tab) m

def widthOutputs (w : RatWeights m) (G d : ℕ) (tab : Table m) : List ℕ :=
  outputs (exprs w G d tab) m

theorem labelE_vars (w : RatWeights m) (G : ℕ) (row : List (Move m)) : (labelE w G row).Vars m :=
  prodE_vars fun e he => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp he
    exact widthE_vars w g G

theorem exprs_vars (w : RatWeights m) (G d : ℕ) (tab : Table m) :
    ∀ e ∈ exprs w G d tab, e.Vars m := by
  intro e he
  simp only [exprs, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with (⟨g, _, rfl⟩ | ⟨row, _, rfl⟩) | rfl
  · exact widthE_vars w g G
  · exact labelE_vars w G row
  · exact ⟨trivial, sumE_vars fun e he => by
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp he
      exact labelE_vars w G row⟩

theorem frame_ys (y : Point m) (r : ℕ) :
    frame (ys y) r = if h : r < m then intBits (y ⟨r, h⟩) else [] := by
  by_cases h : r < m
  · rw [frame_lt (by rw [length_ys]; exact h), dite_eq_left h, ← get_ys y ⟨r, h⟩]
  · rw [frame_ge (by rw [length_ys]; omega), dite_eq_right h]

/-- A count of a feasible point is no longer than the whole input. -/
theorem len_le_input {y : Point m} (hy : y ∈ A.fiber b) (h : Fin m) :
    len (y h : ℤ) ≤ inputLength b := by
  have hle := A.cell_le b ((A.mem_fiber b).mp hy) h
  have hs : (y h).size ≤ (b A.total).natAbs.size := by
    apply Nat.size_le_size
    unfold Model.N at hle
    omega
  have := Finset.single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ A.total)
  unfold inputLength
  rw [len, Int.natAbs_natCast]
  omega

/-- The width values of one fan at a mode. -/
noncomputable def widthVals (fan : Fan F) (w : RatWeights m) (y : Point m) (G : ℕ) : List ℤ :=
  (List.ofFn fun j => List.ofFn fun i => ((Ray.widths fan w.toReal y G).n j i : ℤ)).flatten

/-- `V_j`, the product of the widths of label j. -/
noncomputable def volume (fan : Fan F) (w : RatWeights m) (y : Point m) (G : ℕ) (j : Fin fan.count) : ℕ :=
  ∏ i, (Ray.widths fan w.toReal y G).n j i

theorem exprs_val (fan : Fan F) (w : RatWeights m) (G : ℕ) {y : Point m}
    (hy : IsMode A w.toReal b y) :
    (exprs w G F.dim (table fan)).map (Expr.val (ys y)) =
      widthVals fan w y G ++ List.ofFn (fun j => (volume fan w y G j : ℤ)) ++
        [((2 ^ F.dim * ∑ j, volume fan w y G j : ℕ) : ℤ)] := by
  have hw : ∀ j i, (widthE w (fan.ray j i) G).val (ys y) = ((Ray.widths fan w.toReal y G).n j i : ℤ) :=
    fun j i => by
      rw [widthE_val w G y (Ray.ray_ne_zero fan j i) (Ray.rho_le_one (fan.kernel j i) hy)]
      simp [Ray.widths, Widths.n]
  have hl : ∀ j, (labelE w G (List.ofFn fun i => fan.ray j i)).val (ys y) =
      (volume fan w y G j : ℤ) := fun j => by
    rw [labelE, prodE_val, List.map_ofFn, List.map_ofFn, List.prod_ofFn, volume, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => hw j i
  simp only [exprs, List.map_append, List.map_cons, List.map_nil, table, List.map_flatten,
    List.map_ofFn]
  congr 2
  · unfold widthVals
    congr 1
    congr 1
    funext j
    simp only [Function.comp_apply, List.map_ofFn]
    congr 1
    funext i
    exact hw j i
  · congr 1
    funext j
    exact hl j
  · simp only [totalE, Expr.val, sumE_val, List.map_ofFn]
    push_cast
    congr 1
    rw [List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => hl j

/-- Ticket 23. For fixed weights, `G`, dimension and encoded fan, one program and one budget
are chosen first. At every mode of every right-hand side whose face carries this fan, the
program returns all widths `n_{ji}` of ticket 21, every `V_j = ∏_i n_{ji}` and
`W = 2^d ∑_j V_j`, each of at most `C L` bits, in time at most `soft(L)`. -/
theorem widths_compute (w : RatWeights m) (G d : ℕ) (tab : Table m) :
    ∃ (B : Budget) (C : ℕ), ∀ {s : ℕ} {A : Model s m} {b : RHS s} {F : Face A b}
      (fan : Fan F), table fan = tab → F.dim = d → ∀ y, IsMode A w.toReal b y →
      ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ B.soft (inputLength b) ∧
        Runs (widthProgram w G d tab) (frame (ys y)) T (frame (ys y ++ out)) ∧
        (widthOutputs w G d tab).map (get (ys y ++ out)) =
          widthVals fan w y G ++ List.ofFn (fun j => (volume fan w y G j : ℤ)) ++
            [((2 ^ d * ∑ j, volume fan w y G j : ℕ) : ℤ)] ∧
        ∀ x ∈ (widthOutputs w G d tab).map (get (ys y ++ out)), len x ≤ C * inputLength b := by
  obtain ⟨B, hB⟩ := program_spec (exprs w G d tab) m (exprs_vars w G d tab)
  refine ⟨B, 2 * ((exprs w G d tab).map Expr.coef).sum, ?_⟩
  intro s A b F fan htab hd y hy
  have hL := A.two_le_inputLength b
  obtain ⟨T, out, hT, hrun, hval, hlen⟩ := hB (ys y) (inputLength b) (length_ys y) (by omega)
    (fun i hi => by
      rw [show get (ys y) i = (y ⟨i, hi⟩ : ℤ) from get_ys y ⟨i, hi⟩]
      exact len_le_input hy.1 _)
  have hv := exprs_val fan w G hy
  rw [htab, hd] at hv
  refine ⟨T, out, hT, hrun, ?_, ?_⟩
  · rw [widthOutputs, hval, hv]
  · intro x hx
    rw [widthOutputs, hval] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have h1 := hlen e he
    have h2 : e.coef ≤ ((exprs w G d tab).map Expr.coef).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem he)
    have h3 := Nat.mul_le_mul_right (inputLength b + 1) h2
    nlinarith

end Table

end EntropyFiber.WidthCost
