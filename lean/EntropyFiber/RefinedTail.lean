module
public import EntropyFiber.Mixture
public import EntropyFiber.Sampler
import Mathlib.Tactic.Ring

@[expose] public section
namespace EntropyFiber.RefinedTail
open Cmd Choice

def put (r : ℕ) : List Bool → Cmd
  | [] => .skip
  | a :: l => put r l ;; .push r a

theorem put_runs (r : ℕ) (l : List Bool) (σ : Store) :
    Runs (put r l) σ l.length (Function.update σ r (l ++ σ r)) := by
  induction l with
  | nil => simp [put, Runs.skip]
  | cons a l ih =>
    apply (ih.seq (Runs.push (a := a) (r := r))).congr
    simp

theorem init (k : ℕ) (σ : Store) (h : ∀ r, k ≤ r → σ r = []) :
    ∃ c n, Runs c (fun _ => []) n σ := by
  induction k generalizing σ with
  | zero =>
    have e : σ = fun _ => [] := funext fun r => h r (Nat.zero_le _)
    rw [e]; exact ⟨_, _, Runs.skip⟩
  | succ k ih =>
    obtain ⟨c,n,hc⟩ := ih (Function.update σ k []) (by
      intro r hr
      by_cases e : r = k
      · simp [e]
      · rw [Function.update_of_ne e, h r (by omega)])
    refine ⟨_, _, (hc.seq (put_runs k (σ k) _)).congr ?_⟩
    simp

def tree : ℕ → (List Bool → List Bool) → Cmd
  | 0, f => put 0 (f [])
  | n+1, f => .branch 1 (put 0 (f []))
      (.pop 1 ;; tree n (fun l => f (false :: l)))
      (.pop 1 ;; tree n (fun l => f (true :: l)))

theorem tree_runs (n B : ℕ) (f : List Bool → List Bool) (l w : List Bool)
    (hl : l.length ≤ n) (hf : (f l).length ≤ B) :
    Runs (tree n f) (bank w l) (2*n+1+B) (bank (f l ++ w) []) := by
  induction n generalizing f l with
  | zero =>
    simp at hl
    subst l
    apply ((put_runs 0 (f []) (bank w [])).mono (by omega : _ ≤ 2*0+1+B)).congr
    funext r
    by_cases hr : r = 0 <;> simp [bank, Function.update, hr]
  | succ n ih =>
    rw [tree]
    refine Runs.mono (Runs.branch (T := 2*(n+1)+B) ?_) (by omega)
    cases l with
    | nil =>
      change Runs (put 0 (f [])) _ _ _
      apply ((put_runs 0 (f []) (bank w [])).mono (by omega : _ ≤ 2*(n+1)+B)).congr
      funext r
      by_cases hr : r = 0 <;> simp [bank, Function.update, hr]
    | cons a l =>
      have hp : Runs (.pop 1) (bank w (a::l)) 1 (bank w l) := by
        apply Runs.pop.congr
        funext r
        by_cases hr : r = 1 <;> simp [bank, Function.update, hr]
      have hh := (hp.seq (ih (fun s => f (a::s)) l (by simpa using hl) hf)).mono
        (by omega : _ ≤ 2*(n+1)+B)
      cases a <;> exact hh

theorem shift_bank (w l : List Bool) :
    graft Nat.succ (bank l []) (bank w []) = bank w l := by
  funext r
  cases r with
  | zero => simp [graft, Function.extend, bank]
  | succ r =>
    rw [graft_apply Nat.succ_injective]
    cases r <;> simp [bank]

theorem empty : bank [] [] = fun _ => [] := by funext r; simp [bank]

def Axis (R : Run ℕ) (C : ℕ) (p : Cmd) : Prop :=
  ∀ u t, R.leaf u = some t → ∀ w, ∃ n, Exec p (bank w []) u n 0
    (bank ((unary t.output).reverse ++ w) []) ∧ n ≤ C * (1 + t.steps + t.output)

/-- Run the original selector on private registers, then decode its finite label. -/
theorem trunc_axis {b : ℕ} (hb : 0 < b) :
    ∃ C p, Axis (Mixture.Setup.truncAct b) C p := by
  classical
  let W := Mixture.truncW b
  let E := Mixture.Setup.idxCode b
  let c := chooseCmd E
  let K := scratch b + c.regs.sup id
  have bound : ∀ r, K ≤ r → raw W r = [] := by
    intro r hr
    unfold K scratch baseReg at hr
    simp [raw, baseReg, show ¬r < 3 by omega, show ¬r < 5+2*b by omega,
      show ¬r-(5+2*b) < b by omega]
  obtain ⟨a,A,na,ha,ea⟩ := init K _ bound
  let D := Finset.univ.sup (fun j : Fin b => (E.enc j).length)
  let f := Function.extend E.enc (fun j => (unary j.val).reverse) (fun _ => [])
  let C := A + K*(2*A+1) + 2*K + 2*D+1+b+1
  refine ⟨C, ((a ;; c ;; Division.eraseWork K).rename Nat.succ ;; tree D f), ?_⟩
  intro u t ht w
  obtain ⟨v,hv,rfl⟩ := Sampler.mapOut_leaf.mp ht
  change (actual W E).leaf u = some v at hv
  have hp : v.proposals = 0 := by
    cases hm : (model W E).leaf u with
    | none => rw [choose_none W E (Mixture.total_truncW_pos hb) hm] at hv; contradiction
    | some s =>
      obtain ⟨x,hx,_,hx0,_⟩ := choose_exec W E hm
      rw [hv, Option.some.injEq] at hx
      exact hx.symm ▸ hx0
  obtain ⟨τ,he,ho⟩ := Cmd.leaf_iff.mp hv
  rw [hp] at he
  have len (r : ℕ) : (τ r).length ≤ A + v.steps := by
    have h := ea.length_le r
    simp only [List.length_nil, zero_add] at h
    exact (he.length_le r).trans (Nat.add_le_add_right (h.trans ha) _)
  obtain ⟨m,hm,em⟩ := Division.erase_runs τ K _ len
  have clean : Division.erased τ K = bank (E.enc v.output) [] := by
    funext r
    by_cases hz : r = 0
    · simp [hz, Division.erased, bank, ho]
    by_cases hr : K < r
    · have hn : r ∉ c.regs := fun h => by
        have hle : r ≤ c.regs.sup id := Finset.le_sup (f := id) h
        unfold K at hr
        omega
      simp [Division.erased, hr, he.frame r hn, bound r hr.le, bank, hz]
    · simp [Division.erased, hr, hz, bank]
  rw [clean] at em
  have run := (ea.seq (he.seq em)).rename Nat.succ_injective (bank w [])
  rw [← empty, shift_bank, shift_bank] at run
  have ef : f (E.enc v.output) = (unary v.output.val).reverse := E.injective.extend_apply ..
  obtain ⟨q,hq,eq⟩ := tree_runs D b f (E.enc v.output) w
    (Finset.le_sup (f := fun j => (E.enc j).length) (Finset.mem_univ _)) (by
      rw [ef]; simp [unary])
  rw [ef] at eq
  refine ⟨_, by simpa using run.seq eq, ?_⟩
  change na + (v.steps + m) + q ≤ C * (1 + v.steps + v.output.val)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hC : 2*K+1 ≤ C := by unfold C; omega
  have h := Nat.mul_le_mul_right v.steps hC
  have e : K * (2 * (A + v.steps) + 1) = K*(2*A+1) + 2*K*v.steps := by ring
  rw [e] at hm
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold C at h ⊢
  omega

theorem geo_axis : Axis geo 6 blockCmd := by
  intro u t ht w
  obtain ⟨rfl,_⟩ := geo_leaf ht
  exact ⟨_, block_exec _ _, by omega⟩

theorem shift_axis (b : ℕ) :
    Axis (Mixture.shifted b) 6 (put 0 (List.replicate b true) ;; blockCmd) := by
  intro u t ht w
  obtain ⟨s,hs,rfl⟩ := Sampler.mapOut_leaf.mp ht
  obtain ⟨rfl,_⟩ := geo_leaf hs
  obtain ⟨n,hn,en⟩ := put_runs 0 (List.replicate b true) (bank w [])
  have e : Function.update (bank w []) 0 (List.replicate b true ++ bank w [] 0) =
      bank (List.replicate b true ++ w) [] := by
    funext r
    by_cases hr : r = 0 <;> simp [bank, Function.update, hr]
  rw [e] at en
  simp only [List.length_replicate] at hn
  refine ⟨n+(3*s.output+6), ?_, by dsimp; omega⟩
  have eu : unary (s.output + b) = List.replicate b true ++ unary s.output := by
    rw [Nat.add_comm, unary, List.replicate_add, List.append_assoc]; rfl
  simp only [eu, List.reverse_append, List.reverse_replicate, List.append_assoc]
  exact en.seq (block_exec s.output (List.replicate b true ++ w))

theorem seq_exec (R : ℕ → Run ℕ) (p : ℕ → Cmd) (C : ℕ) (hp : ∀ k, Axis (R k) C (p k))
    (d k : ℕ) : ∃ P : Cmd, ∀ u t, (Mixture.seq R d k).leaf u = some t →
      ∀ w, ∃ n, Exec P (bank w []) u n 0
        (bank (((List.ofFn t.output).flatMap unary).reverse ++ w) []) ∧
        n ≤ C * (d + t.steps + ∑ j, t.output j) := by
  induction d generalizing k with
  | zero =>
    refine ⟨.skip, ?_⟩
    intro u t ht w
    simp [Mixture.seq, Mixture.pureRun] at ht
    obtain ⟨rfl,rfl⟩ := ht
    exact ⟨0, by simpa using (Exec.skip (σ := bank w [])), Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨Q,hQ⟩ := ih (k+1)
    refine ⟨p k ;; Q, ?_⟩
    intro u t ht w
    rw [Mixture.seq] at ht
    obtain ⟨a,b,x,y,rfl,hx,hy,rfl⟩ := (Run.bind_leaf _).mp ht
    obtain ⟨z,hz,rfl⟩ := Sampler.mapOut_leaf.mp hy
    obtain ⟨m,em,hm⟩ := hp k a x hx w
    obtain ⟨n,en,hn⟩ := hQ b z hz ((unary x.output).reverse ++ w)
    refine ⟨m+n, ?_, ?_⟩
    · simpa [List.ofFn_succ, Mixture.push] using em.seq en
    · simp only [Fin.sum_univ_succ, Mixture.push, Fin.cons_zero, Fin.cons_succ]
      apply (Nat.add_le_add hm hn).trans
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)

theorem Axis.mono {R : Run ℕ} {C D : ℕ} {p : Cmd} (h : Axis R C p) (le : C ≤ D) :
    Axis R D p := by
  intro u t ht w
  obtain ⟨n,e,l⟩ := h u t ht w
  exact ⟨n,e,l.trans (Nat.mul_le_mul_right _ le)⟩

theorem tail_exists (b₀ d : ℕ) (hb : 0 < b₀) :
    ∃ (C : ℕ) (P : Fin d → Cmd), ∀ (i : Fin d) (u : List Bool) (t : Trace (Point d)),
      (Mixture.seq (Mixture.Setup.axisAct b₀ i.val) d 0).leaf u = some t →
      ∃ n : ℕ, Cmd.Exec (P i) (fun _ => []) u n 0
        (Choice.bank ((List.ofFn t.output).flatMap Choice.unary).reverse []) ∧
        n ≤ C * (1 + t.steps + ∑ k, t.output k) := by
  obtain ⟨A,a,ha⟩ := trunc_axis hb
  let C := A + 6
  have ax (i : Fin d) (k : ℕ) : ∃ p, Axis (Mixture.Setup.axisAct b₀ i.val k) C p := by
    unfold Mixture.Setup.axisAct
    split
    · exact ⟨_, ha.mono (by unfold C; omega)⟩
    split
    · exact ⟨_, (shift_axis b₀).mono (by unfold C; omega)⟩
    · exact ⟨_, geo_axis.mono (by unfold C; omega)⟩
  choose p hp using ax
  choose P hP using fun i => seq_exec _ (p i) C (hp i) d 0
  refine ⟨C * (d+1), P, ?_⟩
  intro i u t ht
  obtain ⟨n,e,h⟩ := hP i u t ht []
  refine ⟨n, by simpa [empty] using e, h.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

end EntropyFiber.RefinedTail
