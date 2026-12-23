module
public import EntropyFiber.Corner
public import EntropyFiber.Test.Shift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test.Corner
open EntropyFiber.Corner EntropyFiber.Test.Shifts Shift Finset
noncomputable section

/-! ## Exact short-direction factor (Section 13.4) -/

/-- Two units added to a cell of 3 with weight 2: `2² / (4 · 5) = 1/5`,
unreduced numerator 4 and denominator 20. -/
theorem shortCell_add :
    shortCellFactor 2 3 2 = 1 / 5 ∧ shortCellNum 2 3 2 = 4 ∧ shortCellDen 2 3 2 = 20 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [shortCellFactor, prod_range_succ]
  · norm_num [shortCellNum]
  · norm_num [shortCellDen, prod_range_succ]

/-- Two units removed from a cell of 3 with weight 2: `(3 · 2) / 2² = 3/2`,
unreduced numerator 6 and denominator 4. -/
theorem shortCell_remove :
    shortCellFactor 2 3 (-2) = 3 / 2 ∧ shortCellNum 2 3 (-2) = 6 ∧
      shortCellDen 2 3 (-2) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [shortCellFactor, prod_range_succ]
  · norm_num [shortCellNum, prod_range_succ]
  · norm_num [shortCellDen]

/-- The unreduced integer pair represents the factor in both cases. -/
theorem shortCell_num_den :
    shortCellFactor 2 3 2 = (shortCellNum 2 3 2 : ℚ) / shortCellDen 2 3 2 ∧
    shortCellFactor 2 3 (-2) = (shortCellNum 2 3 (-2) : ℚ) / shortCellDen 2 3 (-2) :=
  ⟨shortCellFactor_eq_num_div_den (by norm_num) 3 2,
    shortCellFactor_eq_num_div_den (by norm_num) 3 (-2)⟩

/-! ## The pair model at the mode (1,1) -/

/-- Rational unit weights on two cells. -/
def oneQ : RatWeights 2 := ⟨fun _ => 1, fun _ => one_pos⟩

theorem oneQ_toReal : oneQ.toReal = one 2 :=
  Subtype.ext (funext fun _ => Rat.cast_one)

theorem oneQ_mode : IsMode pair oneQ.toReal (tot 2) ![1,1] := oneQ_toReal ▸ two_mode

/-- One increment and one decrement require four multiplications in either cone. -/
theorem pair_stage2 (j : Fin Gp.count) :
    let out := shortCalls oneQ ![1,1] (Shift.part (G := Gp) j kone univ)
    ∃ t, CallExec out.1 t ∧ out.1.length = 4 ∧ out.2.value = 1 / 2 := by
  intro out
  have H : Hyp (G := Gp) oneQ.toReal j kone ![1,1] 1 (Bstar 2 (pairFace 2 two_pos).dim 1) 1 := by
    rw [oneQ_toReal]
    exact hyp j
  have h := corner_stage2_exec (w := oneQ) H
  dsimp only at h
  rw [(all_short j).1] at h
  obtain ⟨t,ht,hl,_,_,hv⟩ := h
  refine ⟨t,ht,hl.trans ?_,hv.trans ?_⟩
  · have he (i : Fin 2) : Shift.part (G := Gp) j kone univ i = pairRay j i := by
      simp only [Shift.part,Fintype.sum_subsingleton _ i₀,kone]
      simp [Gp,pairFan]
    simp only [he]
    fin_cases j <;> decide
  · have hk : Shift.keep univ kone = kone := by funext i; simp [Shift.keep]
    have hc := shortProduct_cast (G := Gp) oneQ ![1,1] j kone (feasible_one j) univ
    rw [hk,oneQ_toReal,(all_short j).2.2] at hc
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hc

/-- Opposite rays at counts (1,2) produce 2 and 1/2, hence arguments ±1/3.
Four multiplications and two combine calls are needed in each direction. -/
theorem pair_direction (j : Fin 2) :
    let Y : Point 2 := ![1,2]
    let g := pairRay j
    let cs := directionCalls oneQ Y g
    let x := (rayProduct oneQ Y g).2
    ∃ t, CallExec cs t ∧ cs.length = 6 ∧
      (argNum x : ℚ) / (argDen x).natAbs = (if j = 0 then 1 / 3 else -1 / 3) := by
  intro Y g cs x
  have hy : ∀ h, (Y h).size ≤ 2 := by dsimp only [Y]; decide
  have hp : ∀ h, g h ≠ 0 → 0 < Y h := by
    intro h _
    dsimp only [Y]
    fin_cases h <;> decide
  obtain ⟨hs,t,ht,hl,_⟩ := direction_exec (d := 1) (v := 1) oneQ Y g hy hp
    (Ge := 1) (pairRay_le j)
  refine ⟨t,ht,hl.trans ?_,hs.2.2.2.2.trans ?_⟩
  · rw [directionOps,unitMoves_card]
    dsimp only [g]
    fin_cases j <;> decide
  · dsimp only [g,Y]
    fin_cases j <;> norm_num [Series.dirArgQ,dirRat,oneQ,pairRay,Fin.prod_univ_two]

/-- At z = -1/3, the first two odd terms scaled by 2k for k = 3
give -56/27. Both the execution count and signed result are checked. -/
theorem negative_series :
    let z : Division.Fraction := ⟨-1,3,by decide⟩
    let out := seriesCalls z 3 2
    ∃ t, CallExec out.1 t ∧ out.1.length = 9 ∧ out.2.value = -56 / 27 := by
  intro z out
  have hz : z.width ≤ (stage3 2 1 1 1 2 1).len := by
    have : z.width = 2 := by decide
    dsimp only [stage3]
    omega
  obtain ⟨t,ht,hl,_,_⟩ := seriesCalls_exec (k := 3) (T := 2) hz (by decide)
  refine ⟨t,ht,hl,?_⟩
  rw [show out = seriesCalls z 3 2 from rfl,seriesCalls_value]
  norm_num [z,Division.Fraction.value,Series.dirSeriesQ,sum_range_succ]

/-- With three terms the Taylor polynomial at -1 is 1 - 1 + 1/2. -/
theorem negative_exp_horner :
    let x : Division.Fraction := ⟨-1,1,by decide⟩
    let out := expHorner x 0 3
    ∃ t, CallExec out.1 t ∧ out.1.length = 9 ∧ out.2.value = 1 / 2 := by
  intro x out
  have hw (i : ℕ) (_ : 0 ≤ i) (hi : i < 0+3) :
      x.width + (reciprocalSucc i).width + (natFrac 1).width + 1 ≤ 6 := by
    have := reciprocalSucc_width i
    rw [show x.width = 1 by decide,show (natFrac 1).width = 1 by decide]
    omega
  obtain ⟨t,ht,hl,_,_⟩ := horner_exec x reciprocalSucc (fun _ => natFrac 1)
    (n := 19) (by decide) 0 3 hw (by decide)
  refine ⟨t,ht,hl,?_⟩
  dsimp only [out]
  rw [expHorner_value]
  norm_num [Exp.taylorPoly,x,Division.Fraction.value,sum_range_succ,Nat.factorial]

/-- The cutoff at -b emits no Taylor calls, including at equality. -/
theorem exp_at_cutoff :
    expCalls ⟨-2,1,by decide⟩ 2 = ([],natFrac 0) := by
  unfold expCalls
  rw [ite_eq_left]
  rw [projectFrac_value]
  norm_num [Division.Fraction.value]

/-- The short move removes six units, the long move adds four.
Only the short move affects the base count. -/
theorem displacement_mixed :
    let row := displacementRow 8 ![2,4] ![-3,1] {0}
    row.2 = (-6,4,2) ∧ row.1.length = 5 ∧
      ∃ t, CallExec row.1 t ∧ t ≤ 5 * arithStepCost 6 := by
  intro row
  obtain ⟨t,r,l,h⟩ := displacementRow_exec (k := ![2,4]) (g := ![-3,1])
    (y := 8) (K := 4) (Ge := 3) (n := 6) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) {0}
  refine ⟨?_,l,t,r,h⟩
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  simp only [row,displacementRow,supportRow_value,sum_map_toList,hc,sum_singleton]
  rfl

/-- On the two-cell example, threshold 1 leaves both rays long, while
threshold 2 includes equality and marks both short. -/
theorem classify_boundary (j : Fin Gp.count) (i) :
    (signCall (testRow ![1,1] (Gp.ray j i) 1)).output 0 = [true] ∧
    (signCall (testRow ![1,1] (Gp.ray j i) 2)).output 0 = [false] := by
  have hm : Ray.minCount ![1,1] (Gp.ray j i) = 2 := by
    obtain ⟨h,_,he⟩ := Ray.minCount_mem ![1,1] (Ray.ray_ne_zero Gp j i)
    rw [← he]
    fin_cases h <;> rfl
  have ha := short_flag (G := Gp) ![1,1] j i 1 1
  have hb := short_flag (G := Gp) ![1,1] j i 2 1
  simpa [Shift.shortSet,hm] using And.intro ha hb

/-- At q = 16 the fourth doubling suffices. At q = 17 one more is needed. -/
theorem order_boundary :
    (selectCall (natFrac 16) (natFrac (2^4)) [true] [false]).output 3 = [true] ∧
    (selectCall (natFrac 17) (natFrac (2^4)) [true] [false]).output 3 = [false] ∧
    (selectCall (natFrac 17) (natFrac (2^5)) [true] [false]).output 3 = [true] := by
  rw [order_flag,order_flag,order_flag]
  simp [Nat.clog_le_iff_le_pow one_lt_two]

/-- The same digit loop handles padded zero, one, a power of two and its successor. -/
theorem order_log_runs :
    Cmd.Runs orderLogProgram (natFrac 0).store (3*arithStepCost 5) (natFrac 0).store ∧
    Cmd.Runs orderLogProgram (natFrac 1).store (3*arithStepCost 5) (natFrac 0).store ∧
    Cmd.Runs orderLogProgram (natFrac 16).store (11*arithStepCost 5) (natFrac 4).store ∧
    Cmd.Runs orderLogProgram (natFrac 17).store (13*arithStepCost 5) (natFrac 5).store := by
  have h (q : ℕ) (hq : q.size ≤ 5) := orderLogProgram_runs (n := 5) (q := q) (by decide) hq
  simp only [← size_pred_eq_clog] at h
  exact ⟨h 0 (by decide),h 1 (by decide),h 16 (by decide),h 17 (by decide)⟩

/-- The division at the end must leave a unit denominator for either remainder. -/
theorem order_program_runs :
    Cmd.Runs orderProgram (orderInput 11 0 3) (68*arithStepCost 28) (natFrac 6).store ∧
    Cmd.Runs orderProgram (orderInput 12 1 4) (88*arithStepCost 36) (natFrac 8).store := by
  have h0 : Series.truncOrder 11 0 3 = 6 := by simp [Series.truncOrder]
  have h1 : Series.truncOrder 12 1 4 = 8 := by
    unfold Series.truncOrder
    rw [← size_pred_eq_clog]
    decide
  have a := orderProgram_runs (b := 11) (C := 0) (v := 3) (n := 28)
    (by decide) (by decide) (by rw [h0])
  have b := orderProgram_runs (b := 12) (C := 1) (v := 4) (n := 36)
    (by decide) (by decide) (by rw [h1])
  rw [h0] at a
  rw [h1] at b
  exact ⟨a,b⟩

theorem order_zero :
    (orderCalls 11 0 3).getLast?.map (fun c => c.output 0) = some (intBits 6) ∧
    ∃ t, CallExec (orderCalls 11 0 3) t ∧ t ≤ 68 * arithStepCost 28 := by
  have he : Series.truncOrder 11 0 3 = 6 := by simp [Series.truncOrder]
  have h := order_exec (b := 11) (C := 0) (v := 3) (n := 28)
    (by decide) (by decide) (by rw [he])
  rw [he] at h
  exact ⟨by rw [order_output _ _ _ (by decide),he]; norm_num,h⟩

theorem factor_inputs :
    (factorCall 4 2 1).output 0 = intBits 6 ∧
    (factorCall 4 (-2) 1).output 0 = intBits 3 := by
  rw [factor_output,factor_output]
  norm_num [countStep]

theorem base_inputs :
    (∃ t, CallExec (baseInputs 0 0) t ∧ t ≤ 2*arithStepCost 4) ∧
    (cellInvCall 0).output 1 = intBits 1 ∧
    (upperCallInput 0).output 0 = intBits 0 ∧
    (upperCallInput (-3)).output 0 = intBits 2 ∧
    (upperCallInput 3).output 0 = intBits 3 := by
  refine ⟨baseInputs_exec (by decide) (by decide),?_,?_,?_,?_⟩
  · simpa using (base_outputs 0 0).1
  · rw [upper_result]; norm_num [powerCount]
  · rw [upper_result]; norm_num [powerCount]
  · rw [upper_result]; norm_num [powerCount]

theorem inverse_counts :
    Cmd.Runs cellInvProgram (Division.pairStore [] (intBits 0)) 8 (cellInv 1).store ∧
    Cmd.Runs cellInvProgram (Division.pairStore [] (intBits 8)) 8 (cellInv 8).store ∧
    Cmd.Runs cellInvProgram (Division.pairStore [] (intBits 3)) 8 (cellInv 3).store :=
  ⟨cellInv_runs 0,cellInv_runs 8,cellInv_runs 3⟩

theorem upper_signed :
    Cmd.Runs upperProgram (displacementStore (-8)) (9 + arithStepCost 4) (natFrac 7).store ∧
    Cmd.Runs upperProgram (displacementStore 8) (9 + arithStepCost 4) (natFrac 8).store ∧
    Cmd.Runs upperProgram (displacementStore 0) (9 + arithStepCost 4) (natFrac 0).store := by
  exact ⟨upperProgram_runs (H := -8) (by decide) (by decide),
    upperProgram_runs (H := 8) (by decide) (by decide),
    upperProgram_runs (H := 0) (by decide) (by decide)⟩

theorem coefficient_tables :
    (denomCalls 2 3).map ArithCall.output = [1,3,5].map (fun n => (natFrac n).store) ∧
    (denomCalls 1 3).map ArithCall.output = [1,2,3].map (fun n => (natFrac n).store) := by
  rw [denom_table,denom_table]
  exact ⟨rfl,rfl⟩

theorem coefficient_signs :
    (numeratorCalls 2 1).map (fun c => c.output 0) = [intBits 1,intBits 5] ∧
    (numeratorCalls (-2) 1).map (fun c => c.output 0) = [intBits (-1),intBits (-1)] := by
  rw [numerator_outputs,numerator_outputs]
  norm_num [cellCoeff,coeffSign,Series.powerSum,powerCount,sum_range_succ]

theorem precision_example :
    (precisionCalls 3 2).map ArithCall.output =
      [5,7,15,16,128,12,10].map (fun n => (natFrac n).store) ∧
    (doublingCalls 12).getLast?.map ArithCall.output = some (natFrac 4096).store ∧
    ∃ t, CallExec (precisionSetup 3 2) t ∧ t ≤ 21 * arithStepCost 16 := by
  exact ⟨precision_outputs 3 2,doubling_last 11,precision_exec (by decide)⟩

theorem cutoff_flag :
    (selectCall (signedFrac (-2)) (cutoffFrac 2) [true] [false]).output 3 = [true] := by
  rw [cutoff_output]
  norm_num [signedFrac,Division.Fraction.value]

theorem clip_both :
    (∃ t, CallExec (clipCalls (-2) 10 3) t ∧ t ≤ 6 * arithStepCost 4) ∧
    (lowerCall (-2)).output 3 = intBits 0 ∧ (upperCall 10 8).output 3 = intBits 8 ∧
    Exp.clipUnit ((-2 : ℚ)/2^3) (10/2^3) = (0,1) := by
  refine ⟨clip_exec (by decide) (by decide) (by decide) (by decide),?_,?_,?_⟩
  · rw [(clip_outputs (-2) 10 8).1]; norm_num
  · rw [(clip_outputs (-2) 10 8).2]; norm_num
  · norm_num [Exp.clipUnit]

/-- Computing the sums through degree two at n = 3 takes seven plus ten calls. -/
theorem sums_three :
    ∃ t, CallExec (powerCalls 3 2) t ∧ (powerCalls 3 2).length = 17 ∧
      Series.powerSum 3 2 = 14 := by
  obtain ⟨t,h,hl,_⟩ := powerCalls_exec (n := 3) (T := 2) (r := 13) (by decide)
  refine ⟨t,h,hl.trans ?_,?_⟩
  · norm_num [Series.powerSumOps,sum_range_succ]
  · norm_num [Series.powerSum,sum_range_succ]

/-- Removing two units uses powers only through n = 1, while adding two
uses n = 2. Both second-order corrections require four arithmetic calls. -/
theorem cell_two (H : ℤ) (h : H = 2 ∨ H = -2) :
    let out := cellCalls 4 H 0 2
    ∃ t, CallExec out.1 t ∧ out.1.length = 4 ∧
      out.2.value = (if 0 < H then -19/32 else -9/32) := by
  intro out
  have hd : H.natAbs ≤ 4 := by omega
  obtain ⟨t,ht,hl,_⟩ := cellCalls_exec (Y := 4) (L := 3) (T := 2) hd
    (by decide) (by decide) 0 2 (by decide)
  refine ⟨t,ht,hl,(cellCalls_value hd 2).trans ?_⟩
  rcases h with rfl | rfl <;>
    norm_num [Series.cellCorrSeriesQ,Series.powerSum,sum_range_succ]

theorem cell_empty : (cellCalls 0 0 0 2).2.value = 0 := by
  rw [cellCalls_value (by decide),Series.cellCorrSeriesQ_zero]

/-- Two steps along either ray leave the fiber, so the corner is infeasible. -/
def ktwo : Point (pairFace 2 two_pos).dim := fun _ => 2

theorem shifted_two_neg (j : Fin Gp.count) : ∃ h, shifted (G := Gp) ![1,1] j ktwo h < 0 := by
  have hs : ∀ h, shifted (G := Gp) ![1,1] j ktwo h = (![1,1] : Point 2) h + 2 * pairRay j h := by
    intro h
    simp only [shifted, Fintype.sum_subsingleton _ i₀, ktwo]
    simp [Gp, pairFan]
  fin_cases j
  · exact ⟨1, by rw [hs]; decide⟩
  · exact ⟨0, by rw [hs]; decide⟩

/-- Infeasible corner: the certified interval is exactly `[0, 0]`. -/
theorem infeasible_corner (j : Fin Gp.count) (p K : ℕ) :
    cornerInterval (G := Gp) oneQ ![1,1] 1 j ktwo p K = (0, 0) := by
  unfold cornerInterval
  rw [ite_eq_right]
  intro hf
  obtain ⟨h, hh⟩ := shifted_two_neg j
  exact absurd (hf h) (not_le.mpr hh)

/-- The first negative sign rejects the corner. No later stage is charged. -/
theorem reject_calls (j : Fin Gp.count) :
    let c : Corner (Ray.widths Gp oneQ.toReal ![1,1] 1) := ⟨j,ktwo,1,le_rfl⟩
    let r := cornerOracle (G := Gp) oneQ ![1,1] 1 c
    CallsWithin (supportCalls (G := Gp) ![1,1] j ktwo) r.steps ∧
      (signCall (shifted (G := Gp) ![1,1] j ktwo)).output 0 = [false] ∧
      r.lo = 0 ∧ r.hi = 0 := by
  intro c r
  have h := corner_calls_within (G := Gp) (w := oneQ) (Ge := 1)
    (fun j _ h => pairRay_le j h) oneQ_mode c
  have hn : ¬∀ i, 0 ≤ shifted (G := Gp) ![1,1] c.j c.k i := by
    obtain ⟨i,hi⟩ := shifted_two_neg j
    exact fun hf => (not_le.mpr hi) (hf i)
  dsimp only [CornerCalls] at h
  rw [ite_eq_right hn] at h
  exact ⟨h.1,h.2.1,congrArg Prod.fst h.2.2,congrArg Prod.snd h.2.2⟩

theorem accept_calls (j : Fin Gp.count) :
    let c : Corner (Ray.widths Gp oneQ.toReal ![1,1] 1) := ⟨j,kone,1,le_rfl⟩
    let r := cornerOracle (G := Gp) oneQ ![1,1] 1 c
    CornerCalls (G := Gp) oneQ ![1,1] 1 j kone 1 c.K r.steps ∧
      (signCall (shifted (G := Gp) ![1,1] j kone)).output 0 = [true] := by
  intro c r
  refine ⟨corner_calls_within (G := Gp) (w := oneQ) (Ge := 1)
    (fun j _ h => pairRay_le j h) oneQ_mode c,?_⟩
  simp [signCall,feasible_one j]

/-- Feasible corner `k = 1`, `p = 1`: the exact value `2^K R = 2^K / 2` (all directions short,
`L_* = 0`) lies in the certified interval `⊆ [0, 1]` of width `≤ 2^(-5)`, with endpoints on
`2^(-8) ℤ`. -/
theorem pair_corner (j : Fin Gp.count) :
    let c : Corner (Ray.widths Gp oneQ.toReal ![1,1] 1) := ⟨j, kone, 1, le_rfl⟩
    let lh := cornerInterval (G := Gp) oneQ ![1,1] 1 c.j c.k c.p c.K
    0 ≤ lh.1 ∧ (lh.1 : ℝ) ≤ 2 ^ c.K / 2 ∧ 2 ^ c.K / 2 ≤ (lh.2 : ℝ) ∧ lh.2 ≤ 1 ∧
      lh.2 - lh.1 ≤ 1 / 32 ∧
      (∃ a : ℤ, lh.1 = (a : ℚ) / 2 ^ 8) ∧ (∃ b : ℤ, lh.2 = (b : ℚ) / 2 ^ 8) := by
  intro c lh
  obtain ⟨h0, hlo, hhi, h1, hw, -, ha, hb⟩ :=
    cornerInterval_spec (G := Gp) (fun j _ h => pairRay_le j h) oneQ_mode c
  have hz : (2 : ℝ) ^ c.K * ratio oneQ.toReal ![1,1] (shifted (G := Gp) ![1,1] c.j c.k) =
      2 ^ c.K / 2 := by
    have hr : ratio oneQ.toReal ![1,1] (shifted (G := Gp) ![1,1] j kone) =
        ratio (one 2) ![1,1] (shifted (G := Gp) ![1,1] j kone) := by rw [oneQ_toReal]
    change (2 : ℝ) ^ c.K * ratio oneQ.toReal ![1,1] (shifted (G := Gp) ![1,1] j kone) = _
    rw [hr]
    change (2 : ℝ) ^ c.K * Gp.rel (one 2) ![1,1] j kone = _
    rw [(all_short j).2.2]
    ring
  rw [hz] at hlo hhi
  exact ⟨h0, hlo, hhi, h1, hw.trans_eq (by norm_num), ha, hb⟩

/-- The uniform statement for the pair fan: one exponent and one budget serve every mode and
every corner, with the full `CornerSpec` (enclosure, `[0, 1]`, width, `[0, 0]` on infeasible
corners, `poly(v) soft(L + v)` steps) and dyadic endpoints. -/
theorem pair_oracle :
    ∃ (deg : ℕ) (B : Budget),
      ∀ {y : Point 2} (_ : IsMode pair oneQ.toReal (tot 2) y)
        (c : Corner (Ray.widths Gp oneQ.toReal y 1)),
        let r := cornerOracle (G := Gp) oneQ y 1 c
        CornerSpec (G := Gp) (W := Ray.widths Gp oneQ.toReal y 1) oneQ.toReal y B deg c r ∧
        (∃ a : ℤ, r.lo = (a : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
        (∃ b' : ℤ, r.hi = (b' : ℚ) / 2 ^ Exp.gridPrec c.p) :=
  cornerOracle_spec (G := Gp) oneQ 1 (fun j _ h => pairRay_le j h)

/-! ## Connected corner program -/

/-- The loop guard becomes empty at zero. At four the first body sees three.
Both cases preserve the negative accumulator. -/
theorem counter_boundary :
    let a := intBits (-3)
    Cmd.Runs Eval.tickWithAcc (Division.pairStore (intBits 0) a) 1168 (Division.pairStore [] a) ∧
    Cmd.Runs Eval.tickWithAcc (Division.pairStore (intBits 4) a) 1636
      (Division.pairStore (intBits 3) a) := by
  intro a
  have h0 := Eval.tickWithAcc_runs 0 a
  have h4 := Eval.tickWithAcc_runs 4 a
  rw [show (intBits ((0 : ℕ) : ℤ)).length = 2 by decide] at h0
  rw [show (intBits ((4 : ℕ) : ℤ)).length = 4 by decide] at h4
  exact ⟨h0,h4⟩

/-- Empty sum, constant term, and cubic powers computed with the same finite difference formula. -/
theorem difference_examples :
    (∑ j ∈ range 4, ((0 : ℕ).choose (j+1) : ℤ) * Eval.difference 3 j) = 0 ∧
    (∑ j ∈ range 1, ((5 : ℕ).choose (j+1) : ℤ) * Eval.difference 0 j) = 5 ∧
    (∑ j ∈ range 4, ((5 : ℕ).choose (j+1) : ℤ) * Eval.difference 3 j) = 225 := by
  rw [← Eval.powerSum_difference 0 3,← Eval.powerSum_difference 5 0,← Eval.powerSum_difference 5 3]
  norm_num [Series.powerSum,sum_range_succ]

/-- The two endpoints share a grid even when precision varies independently of the depth. -/
theorem origin_high {s m : ℕ} {A : Model s m} {T : FanFamily A} {w : RatWeights m}
    (u : Query T w) (zero : ∀ j, u.c.k j = 0) : u.tick true = 2^Exp.gridPrec u.c.p := by
  have hk : u.c.K = 0 := by simp [Corner.K,zero]
  have hr : ratio w.toReal u.y (shifted (G := T.fan u.face) u.y u.c.j u.c.k) = 1 := by
    have hs : shifted (G := T.fan u.face) u.y u.c.j u.c.k = fun h => (u.y h : ℤ) := by
      funext h
      simp [shifted,zero]
    rw [hs]
    simp [ratio,(q_pos w.toReal u.y).ne']
  obtain ⟨_,_,hh,h1,_⟩ := cornerInterval_spec (G := T.fan u.face) (T.entry_le u.face) u.mode u.c
  change (2 : ℝ)^u.c.K * ratio w.toReal u.y
    (shifted (G := T.fan u.face) u.y u.c.j u.c.k) ≤ (u.interval.2 : ℝ) at hh
  rw [hk,hr,pow_zero,one_mul] at hh
  have he : u.interval.2 = 1 := le_antisymm h1 (by exact_mod_cast hh)
  have hi : (1 : ℚ) = (u.tick true : ℚ) / 2^Exp.gridPrec u.c.p := he.symm.trans (u.tick_value true)
  rw [eq_div_iff (by positivity),one_mul] at hi
  exact_mod_cast hi.symm

def pairQuery (T : FanFamily pair) (j : Fin (T.fan (pairFace 2 two_pos)).count) (k p : ℕ) :
    Query T oneQ :=
  ⟨tot 2,pairFace 2 two_pos,![1,1],oneQ_mode,⟨j,fun _ => k,p+1,Nat.succ_pos _⟩⟩

/-- In either direction, a displacement of two from (1,1) must output two zeros. -/
theorem pair_reject_program (T : FanFamily pair)
    (j : Fin (T.fan (pairFace 2 two_pos)).count) (p : ℕ) :
    let u := pairQuery T j 2 p
    Cmd.Exec (cornerProgram T oneQ) u.args.store [] u.result.steps 0 (u.args.output 0 0) := by
  intro u
  apply u.reject
  let G := T.fan (pairFace 2 two_pos)
  obtain ⟨h,hh⟩ := Ray.exists_neg (G.kernel j i₀) (Ray.ray_ne_zero G j i₀)
  refine ⟨h,?_⟩
  change shifted (G := G) ![1,1] j ktwo h < 0
  have hy : (![1,1] : Point 2) h = 1 := by fin_cases h <;> rfl
  rw [shifted,hy,Fintype.sum_subsingleton _ i₀]
  change ((1 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) * G.ray j i₀ h < 0
  omega

/-- The same program at the origin with precision p+1 returns an upper tick of 2^(p+8). -/
theorem pair_origin_program (T : FanFamily pair)
    (j : Fin (T.fan (pairFace 2 two_pos)).count) (p : ℕ) :
    let u := pairQuery T j 0 p
    ∃ lo, Cmd.Exec (cornerProgram T oneQ) u.args.store [] u.result.steps 0
      (u.args.output lo (2^(p+8))) ∧ 2^(p+8)-8 ≤ lo ∧ lo ≤ 2^(p+8) := by
  intro u
  have he : u.tick true = 2^(p+8) := origin_high u (fun _ => rfl)
  have run := u.exec
  have hb := u.tick_bounds
  rw [he] at run hb
  exact ⟨_,run,by omega,hb.2.1⟩

/-- Use odd registers for the corner program while a live caller retains every even register. -/
theorem interleaved {s m : ℕ} {A : Model s m} {T : FanFamily A} {w : RatWeights m}
    (u : Query T w) (σ : Cmd.Store)
    (h : ∀ j ∈ (cornerProgram T w).regs, σ (2*j+1) = u.args.store j) :
    ∃ τ, Cmd.Exec ((cornerProgram T w).rename (fun r => 2*r+1)) σ [] u.result.steps 0 τ ∧
      (∀ j, τ (2*j) = σ (2*j)) ∧
      τ (2*outputBase m+1) = intBits (u.tick false) ∧
      τ (2*(outputBase m+1)+1) = intBits (u.tick true) := by
  have hf : Function.Injective (fun r : ℕ => 2*r+1) := by
    intro i j he
    dsimp only at he
    omega
  refine ⟨_,u.exec_on_regs σ hf h,?_,?_,?_⟩
  · intro j
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_self]

/-- A box uses the upper endpoint at the lower corner and the lower endpoint at
the upper corner. Both calls run on the same store and charge their exact times. -/
theorem box_corners {s m : ℕ} {A : Model s m} {T : FanFamily A} {w : RatWeights m}
    (l h : Query T w) (σ : Cmd.Store)
    (hl : ∀ j ∈ (cornerProgram T w).regs, σ (2*j+1) = l.args.store j)
    (hh : ∀ j ∈ (cornerProgram T w).regs, σ (2*j) = h.args.store j) :
    ∃ τ, Cmd.Exec (.seq ((cornerProgram T w).rename (fun j => 2*j+1))
        ((cornerProgram T w).rename (fun j => 2*j))) σ [] (l.result.steps + h.result.steps) 0 τ ∧
      τ (2*(outputBase m+1)+1) = intBits (l.tick true) ∧
      τ (2*outputBase m) = intBits (h.tick false) ∧
      l.result.hi = (l.tick true : ℚ) / 2^Exp.gridPrec l.c.p ∧
      h.result.lo = (h.tick false : ℚ) / 2^Exp.gridPrec h.c.p := by
  obtain ⟨ρ,first,keep,_,hi⟩ := interleaved l σ hl
  have hf : Function.Injective (fun r : ℕ => 2*r) := by
    intro i j he
    dsimp only at he
    omega
  have second := h.exec_on_regs ρ hf (fun j hj => (keep j).trans (hh j hj))
  refine ⟨_,first.seq second,?_,?_,l.tick_value true,h.tick_value false⟩
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hi]
  · rw [Function.update_of_ne (by omega),Function.update_self]

end
end EntropyFiber.Test.Corner
