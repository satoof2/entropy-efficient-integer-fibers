module
public import EntropyFiber.Sampler
import Mathlib.Tactic

@[expose] public section
namespace EntropyFiber.RefinedFinish
open Cmd Sampler WidthCost
variable {s m : ℕ} {A : Model s m}
set_option maxHeartbeats 1600000

theorem input_bound (T : FanFamily A) {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
    (hy : IsMode A w b y) (j : Fin (T.fan F).count) (t : Point F.dim)
    (V : Widths (T.fan F)) (hw : ∀ j i, V.exponent j i ≤ (T.widths w F y).exponent j i)
    (a : V.Address j) :
    ∀ x ∈ recInputs y t (fun i => a i) (fun i => V.n j i) (rays (T.fan F) j),
      len x ≤ inputLength b + recConst T + ∑ i, t i := by
  intro x hx
  have hE := exponent_le T F hy j
  simp only [recInputs, List.mem_append, ys, rayFlat, List.mem_ofFn] at hx
  unfold recConst
  rcases hx with ⟨h, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨q, rfl⟩
  · have := len_le_input hy.1 h; omega
  · have h1 := len_nat_le (t i)
    have h2 : t i ≤ ∑ i, t i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have h1 : (a i : ℕ).size ≤ V.exponent j i :=
      Nat.size_le.mpr (a i).isLt
    have := (hw j i).trans (hE i)
    unfold len; rw [Int.natAbs_natCast]; omega
  · have h1 : (V.n j i).size = V.exponent j i + 1 := Nat.size_pow
    have := (hw j i).trans (hE i)
    unfold len; rw [Int.natAbs_natCast]; omega
  · have h1 := T.entry_le F j (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
    have h2 : (((T.fan F).ray j (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).natAbs).size ≤
        T.entry := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h1
    unfold len rays; omega

def limit (m d M : ℕ) (probe : Cmd) :=
  nIn m d + 3 + M + (decideFillCmd d probe).regs.sup id + 1

def factor (m d J K : ℕ) := 14*d + 3*(K+1) + 25*nIn m d + 2*J + 6

noncomputable def program {b : RHS s} (F : Face A b) (T : FanFamily A) (M : ℕ) (probe : Cmd) :=
  Cmd.seq (decideFillCmd F.dim probe)
    (trialTail m F.dim (arrangeCmd (T.fan F) (limit m F.dim M probe)))

theorem move {b : RHS s} {F : Face A b} {G : Fan F} {V : Widths G}
    {j : Fin G.count} {t : Point F.dim} {y : Point m} (a : V.Address j)
    {τ : Store} {K N : ℕ}
    (hk : nIn m F.dim + 3 ≤ K)
    (hz : ∀ i, K ≤ i → τ i = []) (ht : ∀ i, (τ i).length ≤ N)
    (keep : Kept V y j t τ)
    (axes : ∀ i : Fin F.dim, τ (2*i.val) = [] ∧
      Decision.bitsToNat (τ (2*i.val+1)).reverse = (a i).val)
    (hrec : ∀ x ∈ recInputs y t (fun i => a i) (fun i => V.n j i) (rays G j),
      (intBits x).length ≤ N) :
    Runs (arrangeCmd G K) τ (F.dim*(9*N+5) + (Transfer.cost K (nIn m F.dim) N + 2*G.count))
      (outputFrame (recInputs y t (fun i => a i) (fun i => V.n j i) (rays G j))) := by
  have h := AddressPack.axes_runs τ F.dim (fun i hi => (axes ⟨i,hi⟩).1)
  have hb : (∑ i ∈ Finset.range F.dim, (τ (2*i+1)).length) ≤ F.dim*N := by
    simpa using Finset.sum_le_sum (s := Finset.range F.dim) (fun i _ => ht (2*i+1))
  refine (h.mono (show _ ≤ F.dim*(9*N+5) by nlinarith)).seq ?_
  have ha (i : Fin F.dim) : AddressPack.packed τ F.dim (2*i.val+1) = intBits (a i).val := by
    rw [AddressPack.inside _ _ _ i.isLt, (axes i).2]
  let σ := AddressPack.packed τ F.dim
  have upper (r : ℕ) (hr : 2*F.dim ≤ r) : σ r = τ r :=
    AddressPack.outside _ _ _ (by intros; omega)
  have clean (r : ℕ) (hr : K ≤ r) : σ r = [] := by
    have hdim : 2*F.dim ≤ K := by unfold nIn at hk; omega
    rw [upper _ (by omega),hz _ hr]
  have valid (r : ℕ) (x : ℤ) (h : σ r = intBits x) : Transfer.Valid K σ (.inl r) x := by
    refine ⟨?_,h⟩
    by_contra! hn
    rw [clean _ hn] at h
    simp [intBits] at h
  have height : ∀ r, (σ r).length ≤ N := by
    intro r
    by_cases h : ∃ i < F.dim, r = 2*i+1
    · obtain ⟨i,hi,rfl⟩ := h
      let k : Fin F.dim := ⟨i,hi⟩
      have hm : ((a k).val : ℤ) ∈ recInputs y t (fun i => a i) (fun i => V.n j i) (rays G j) := by
        simp only [recInputs,List.mem_append,List.mem_ofFn]
        exact .inr (.inr (.inl ⟨k,rfl⟩))
      exact (congrArg List.length (ha k)).le.trans (hrec _ hm)
    · rw [show σ r = τ r from AddressPack.outside _ _ _ (by push Not at h; exact h)]
      exact ht r
  have hsend := Transfer.send_runs K (N) j t (fun i => a i) σ hk
    ((upper _ (by unfold Setup.base; omega)).trans keep.label)
    (fun i => valid _ _ ((upper _ (by unfold Setup.cell Setup.work Setup.base; omega)).trans (keep.mode i)))
    (fun i => valid _ _ ((upper _ (by unfold Setup.work Setup.base; omega)).trans (keep.blocks i)))
    (fun i => valid _ _ (ha i))
    (fun i => valid _ _ ((upper _ (by unfold Setup.slot; omega)).trans (keep.widths i)))
    height hrec clean
  exact hsend

theorem move_cost (m d J K N : ℕ) (h : 1 ≤ N) :
    N + (d*(9*N+5) + (Transfer.cost K (nIn m d) N + 2*J) + N + 1) ≤
      factor m d J K * N := by
  unfold factor Transfer.cost
  nlinarith [Nat.mul_le_mul_left d h, Nat.mul_le_mul_left K h,
    Nat.mul_le_mul_left (nIn m d) h, Nat.mul_le_mul_left J h]

theorem absorb (C B D : Budget) (c e : ℕ) :
    ∃ R : Budget, ∀ X S z L n r a : ℕ, 1 ≤ S →
      (n : ℝ) ≤ z + (S : ℝ)*C.soft X + B.soft X →
      (r : ℝ) ≤ D.soft (X+c) → a ≤ e*(L+n+(X+c)+r) → S ≤ X →
      (a : ℝ) ≤ e*((z : ℝ)+L) + (S : ℝ)*R.soft X := by
  let U := Budget.unit.scale (1+(c : ℝ)) (by positivity)
  let V := D.scale ((1+(c : ℝ))^(D.degree+1)) (by positivity)
  let W := ((C.join B).join U).join V
  refine ⟨W.scale ((e : ℝ)+1) (by positivity), ?_⟩
  intro X S z L n r a hs hn hr ha hx
  have hu : ((X+c : ℕ) : ℝ) ≤ U.soft X := by
    unfold U
    rw [Budget.soft_scale, Budget.soft_unit, Nat.cast_add]
    have h : (1 : ℝ) ≤ X := by exact_mod_cast hs.trans hx
    nlinarith
  have hv : (r : ℝ) ≤ V.soft X := by
    unfold V
    rw [Budget.soft_scale,mul_comm]
    exact hr.trans (D.soft_split (hs.trans hx) c)
  have hs' : (1 : ℝ) ≤ S := by exact_mod_cast hs
  have hw : C.soft X + B.soft X + U.soft X + V.soft X ≤ W.soft X :=
    (add_le_add_left ((add_le_add_left (Budget.soft_add_le C B X) _).trans
      (Budget.soft_add_le _ U X)) _).trans (Budget.soft_add_le _ V X)
  have h : ((L+n+(X+c)+r : ℕ) : ℝ) ≤ ((z : ℝ)+L) + S*W.soft X := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add]
    have h' := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg S)
    nlinarith [B.soft_nonneg X, U.soft_nonneg X, V.soft_nonneg X]
  rw [Budget.soft_scale]
  have ha' : (a : ℝ) ≤ e * ((L+n+(X+c)+r : ℕ) : ℝ) := by exact_mod_cast ha
  exact ha'.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg e)).trans
    (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S) (W.soft_nonneg X)]))
theorem finish_exists (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m))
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
            (S : ℝ) * R.soft (inputLength b + S) := by
  classical
  obtain ⟨C,hC⟩ := stage_cost_budget T
  obtain ⟨D,hD⟩ := recover_budget m
  by_cases ho : ∃ b : RHS s, ∃ F : Face A b, F.I = I
  case neg =>
    exact ⟨.skip,Budget.unit,0,fun {b} F hi => (ho ⟨b,F,hi⟩).elim⟩
  obtain ⟨b₀,F₀,h₀⟩ := ho
  let c := recConst T + 1
  let E := fun {b : RHS s} (F : Face A b) =>
    factor m F.dim (T.fan F).count (limit m F.dim M probe)
  obtain ⟨R,hR⟩ := absorb C (finishBudget T) D c (E F₀)
  refine ⟨program F₀ T M probe,R,E F₀,?_⟩
  intro b F hi y hy V hw O j t hp σ L S h0 hr hg hz hl hs u v z o hu hv hd hpos
  have eq : program F₀ T M probe = program F T M probe ∧ E F₀ = E F := by
    have hi' := h₀.trans hi.symm
    unfold program E
    rw [T.same F₀ F hi']
    obtain ⟨I₀,e₀,a₀⟩ := F₀
    obtain ⟨I',e',a'⟩ := F
    obtain rfl : I₀ = I' := hi'
    exact ⟨rfl,rfl⟩
  rw [eq.1]
  obtain ⟨τ,n,he,hn,hf,keep,axes⟩ :=
    decideFill_exec hp (fun _ _ h => h.1) hu hv h0 hr hg
  let X := inputLength b + S
  let H := X+c
  let K := limit m F.dim M probe
  let B := emitCost m (inputLength b)
  have hS : 1 ≤ S := by omega
  have hX : S ≤ X := by unfold X; omega
  have hH : 1 ≤ H := by unfold H; omega
  have hrnd : (roundCost (⟨j,t,z.output⟩ : Pre (T.fan F).count F.dim) : ℝ) ≤
      S * C.soft X := by
    rw [roundCost,Nat.cast_sum]
    refine (Finset.sum_le_sum (fun r hr => hC F.dim (T.fan F).count r X F.dim_le
      (T.labels_le F) (hS.trans hX) ((Finset.mem_Icc.mp hr).2.trans (hd.trans hX)))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (by simpa using (Nat.cast_le (α := ℝ)).mpr hd)
      (C.soft_nonneg _)
  have hfill : fillCost V j z.output.depth ≤ fillCost (T.widths w.toReal F y) j z.output.depth := by
    simp only [fillCost,Decision.completionSchedule_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.sum_le_sum
      (fun i _ => Nat.sub_le_sub_right (hw j i) _))) _
  have hn' : ((n+B : ℕ) : ℝ) ≤ z.steps + (S : ℝ)*C.soft X + (finishBudget T).soft X := by
    have hnat : n+B ≤ z.steps + roundCost (⟨j,t,z.output⟩ : Pre (T.fan F).count F.dim) +
        (fillCost (T.widths w.toReal F y) j z.output.depth + B) := by split_ifs at hn <;> omega
    refine (Nat.cast_le.mpr hnat).trans ?_
    rw [Nat.cast_add,Nat.cast_add]
    exact add_le_add (add_le_add le_rfl hrnd) ((finishCost_le T F hy j _).trans
      (Budget.soft_mono _ (Nat.le_add_right _ S)))
  have bound (r a : ℕ) (hr' : (r : ℝ) ≤ D.soft H)
      (ha : a ≤ E F * (L+(n+B)+H+r)) :=
    hR X S z.steps L (n+B) r a hS hn' hr' (by rw [eq.2]; exact ha) hX
  have ht (i : ℕ) : (τ i).length ≤ L+n :=
    (he.length_le i).trans (Nat.add_le_add_right (hl i) _)
  cases ho' : o.output with
  | none =>
    rw [ho'] at hf
    obtain ⟨k,hk,hex⟩ := trialTail_reject (m := m) (d := F.dim) (arrangeCmd (T.fan F) K) hf
    have run := he.seq hex
    rw [List.append_nil] at run
    refine ⟨_,_,run,?_,bound 0 _ (by simpa using D.soft_nonneg H) ?_⟩
    · rw [Function.update_self]; rfl
    · have hE : 6 ≤ E F := by unfold E factor; omega
      exact le_trans (show n+k ≤ 6*(L+(n+B)+H+0) by have := ht 0; omega)
        (Nat.mul_le_mul_right _ hE)
  | some a =>
    have hlen (x : ℤ) (hx : x ∈ recInputs y t (fun i => a i) (fun i => V.n j i)
        (rays (T.fan F) j)) : 1 + len x ≤ H := by
      have := input_bound T F hy j t V hw a x hx
      unfold H X c
      omega
    obtain ⟨r,out,hr',hrun,hval⟩ := hD F.dim F.dim_le y t (fun i => a i)
      (fun i => V.n j i) (rays (T.fan F) j) H hH (fun x hx => by have := hlen x hx; omega)
    have pos := hpos a ho'
    have emit := recoverEmit_runs (Trial.point_mem hy.1 pos) hrun (by
      rw [hval]
      have hc := fun i => Int.toNat_of_nonneg ((Trial.threshold_pos_iff _).mp pos i)
      apply congrArg List.ofFn
      funext i
      exact (hc i).symm)
    let N := L+(n+B)+H+r
    have clean (i : ℕ) (hi : K ≤ i) : τ i = [] := by
      unfold K limit at hi
      rw [he.frame i, hz i (by omega)]
      intro h
      have : i ≤ (decideFillCmd F.dim probe).regs.sup id := Finset.le_sup (f := id) h
      omega
    have hm := move a (N := N) (by unfold K limit; omega) clean
      (fun i => (ht i).trans (by unfold N; omega)) keep
      (fun i => ⟨(axes a ho' i).1,(axes a ho' i).2.1⟩)
      (fun x hx => by rw [length_intBits_len]; exact (hlen x hx).trans (by unfold N; omega))
    obtain ⟨k,hk,hex⟩ := hm.seq emit
    have hb : Exec (trialTail m F.dim (arrangeCmd (T.fan F) K)) τ [] (k+1) 0 _ :=
      .branch (by rw [hf,ho']; exact hex)
    have run := he.seq hb
    rw [List.append_nil] at run
    refine ⟨_,_,run,?_,bound r _ hr' ?_⟩
    · rw [Function.update_self]; rfl
    · refine le_trans ?_ (move_cost m F.dim (T.fan F).count K N (by unfold N; omega))
      have : r + emitCost m (inputLength b) ≤ N := by unfold N B; omega
      have : n ≤ N := by unfold N; omega
      omega

end EntropyFiber.RefinedFinish
