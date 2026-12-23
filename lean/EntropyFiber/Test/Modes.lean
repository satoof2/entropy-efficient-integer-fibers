module

public import EntropyFiber.Modes
public import EntropyFiber.Test.Graver

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace EntropyFiber.Test.ModesTest

open EntropyFiber EntropyFiber.Modes EntropyFiber.Graver EntropyFiber.Test.GraverTest

/-! ## Section 9.2: the integer hole with right-hand side (1,1) -/

/-- Columns (1,0), (1,2), (1,3); the first row is the total. -/
def holeModel : Model 2 3 := ⟨!![1, 1, 1; 0, 2, 3], 0, by decide⟩

def holeRHS : RHS 2 := ![1, 1]

theorem hole_real : holeModel.realFeasible holeRHS ![1/2, 1/2, 0] := by
  refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
  funext i
  fin_cases i <;> simp [holeModel, holeRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

theorem hole_lattice : holeModel.A.mulVec ![1, -1, 1] = holeRHS := by
  decide +kernel

theorem hole_empty : holeModel.fiber holeRHS = ∅ := by
  decide +kernel

/-- Whatever covers and move sets are supplied, the list is empty, and this certifies the hole. -/
theorem hole_list (w : RatWeights 3) {G : Finset (Move 3)} (hG : MoveSet holeModel G)
    (C : RootCover holeModel w.toReal) :
    modeList holeModel w G C.roots (bound holeModel) holeRHS = [] :=
  (modeList_spec hG C near_bound holeRHS).2.2.mpr hole_empty

theorem hole_box (w : RatWeights 3) (G : Finset (Move 3)) (J : Fin 3 → List ℤ) (R : ℕ) :
    boxModes holeModel w G J R holeRHS = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx => by
    have := (Finset.mem_filter.mp hx).2.1
    have hf : x ∈ holeModel.fiber holeRHS := (Model.mem_fiber _ _).mpr this
    simp [hole_empty] at hf

/-! ## Section 9.1: r = 0 and divisibility of the rational center -/

/-- Rows (1,1) and (1,-1): the unique real point is ((b₀+b₁)/2, (b₀-b₁)/2). -/
def halfModel : Model 2 2 := ⟨!![1, 1; 1, -1], 0, by decide⟩

theorem half_even : zeroModes halfModel ![2, 0] = {![1, 1]} := by decide +kernel
theorem half_mixed : zeroModes halfModel ![5, 1] = {![3, 2]} := by decide +kernel
theorem half_odd : zeroModes halfModel ![1, 0] = ∅ := by decide +kernel
theorem half_odd' : zeroModes halfModel ![3, 0] = ∅ := by decide +kernel
theorem trivial_center : zeroModes trivialModel ![5, 2] = {![2, 3]} := by decide +kernel

theorem half_fiber_odd : halfModel.fiber ![1, 0] = ∅ := by decide +kernel
theorem half_fiber_even : halfModel.fiber ![2, 0] = {![1, 1]} := by decide +kernel

/-! ## Ties: two equal weights and total three -/

def pairMoves : Finset (Move 2) := {![1, -1], ![-1, 1]}

theorem pair_moveSet : MoveSet pairModel pairMoves := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · exact graver_kernel (pairModel_graver_mem.mpr (by simpa [pairMoves] using hg))
  · simpa [pairMoves] using pairModel_graver_mem.mp hg

/-- The fit is (3/2, 3/2), covered by the cell [1,2] on both axes; radius one. -/
theorem pair_box : boxModes pairModel unitWeights2 pairMoves (fun _ => [1]) 1 ![3] =
    {![1, 2], ![2, 1]} := by
  decide +kernel

theorem pair_ties : IsMode pairModel unitWeights2.toReal ![3] ![1, 2] ∧
    IsMode pairModel unitWeights2.toReal ![3] ![2, 1] :=
  ⟨isMode_of_mem_boxModes pair_moveSet (by rw [pair_box]; simp),
    isMode_of_mem_boxModes pair_moveSet (by rw [pair_box]; simp)⟩

/-- The boundary points of the fiber are discarded by the local test. -/
theorem pair_boundary : ![0, 3] ∉ boxModes pairModel unitWeights2 pairMoves (fun _ => [0]) 3 ![3] ∧
    ![3, 0] ∉ boxModes pairModel unitWeights2 pairMoves (fun _ => [0]) 3 ![3] := by
  decide +kernel

/-! ## Section 9.14: the 2×2 table with t ∈ [3,4] and radius one -/

def tableMoves : Finset (Move 4) := {![1, -1, -1, 1], ![-1, 1, 1, -1]}

theorem table_moveSet : MoveSet table2x2 tableMoves := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · exact graver_kernel (table2x2_graver_mem.mpr (by simpa [tableMoves] using hg))
  · simpa [tableMoves] using table2x2_graver_mem.mp hg

/-- Cells [3,4], [2,3], [2,3], [3,4]; the candidates t = 2,…,5 leave only t = 4. -/
theorem table_box :
    boxModes table2x2 weights2x2 tableMoves ![[3], [2], [2], [3]] 1 ![12, 6, 6] =
      {![4, 2, 2, 4]} := by
  decide +kernel

theorem table_mode : IsMode table2x2 weights2x2.toReal ![12, 6, 6] ![4, 2, 2, 4] :=
  isMode_of_mem_boxModes table_moveSet (by rw [table_box]; simp)

/-- The spurious branch 12 + 6√2 ∈ (20,21) gives no feasible candidate. -/
theorem table_far :
    boxModes table2x2 weights2x2 tableMoves ![[20], [-15], [-15], [20]] 1 ![12, 6, 6] = ∅ := by
  decide +kernel

/-! ## Constants fixed before b -/

theorem table_candidates : (box (![[3], [2], [2], [3]] : Fin 4 → List ℤ) 1).card ≤ 4 ^ 4 :=
  (card_box_le (d := 1) (fun i => by fin_cases i <;> rfl)).trans (by norm_num)

example : 1 ≤ radius table2x2 := one_le_radius

/-! ## The computable radius (Cramer bound) -/

/-- s = 1, m = 2, largest entry 1: (m+1)·m!·1 = 6 and bound = 2·6+1. -/
theorem pair_bound : bound pairModel = 13 := by decide +kernel

/-- s = 3, m = 4, largest entry 1: gramMax = 3, circuitBound = 5·24·3⁵. -/
theorem table_bound : bound table2x2 = 116641 := by decide +kernel

theorem pair_near : Near pairModel 13 := pair_bound ▸ near_bound

/-! ## Section 9.13: cleared comparison -/

/-- At t = 3 the forward step has ratio 9/8 = 18/16, so the test fails. -/
theorem table_cleared :
    clearedNum weights2x2 ![3, 3, 3, 3] ![1, -1, -1, 1] = 18 ∧
      clearedDen weights2x2 ![3, 3, 3, 3] ![1, -1, -1, 1] = 16 := by
  decide +kernel

/-- At t = 4 both directions pass: 8/25 forward and 1/(9/8) backward. -/
theorem table_cleared_mode :
    certified weights2x2 tableMoves ![4, 2, 2, 4] := by
  rw [certified_iff_cleared]
  decide +kernel

/-! ## Duplicate removal on an axis -/

/-- Cells [1,2] and [2,3] widened by one overlap; eight raw values, five distinct. -/
theorem axis_overlap : (axisRaw [1, 2] 1).length = 8 ∧ (axisList [1, 2] 1).length = 5 := by
  decide +kernel

theorem axis_negative : axisList [-3] 1 = [] := by decide +kernel

/-! ## Machine layer: the compiled certificate and candidate tests -/

def tableMoveList : List (Move 4) := [![1, -1, -1, 1], ![-1, 1, 1, -1]]

/-- The straight-line program on (4,2,2,4) passes every sign test (a mode). -/
theorem prog_mode :
    Prog.Passes (Prog.run [4, 2, 2, 4] (Prog.allOps weights2x2 4 tableMoveList))
      (Prog.readout weights2x2 4 tableMoveList) := by
  decide +kernel

/-- On (3,3,3,3) the forward block computes D − N = 16 − 18 < 0. -/
theorem prog_not_mode :
    ¬ Prog.Passes (Prog.run [3, 3, 3, 3] (Prog.allOps weights2x2 4 tableMoveList))
      (Prog.readout weights2x2 4 tableMoveList) := by
  decide +kernel

/-- Slots 0–3 hold the candidate (4,2,2,4), slots 4–6 hold b = (12,6,6); the residual rows
and the certificate accept it. -/
theorem cand_accept : Prog.CandOK table2x2 weights2x2 tableMoveList ![12, 6, 6]
    [4, 2, 2, 4, 12, 6, 6] := by
  decide +kernel

/-- (4,2,3,3) violates the third row: 4 + 3 ≠ 6. -/
theorem cand_reject : ¬ Prog.CandOK table2x2 weights2x2 tableMoveList ![12, 6, 6]
    [4, 2, 3, 3, 12, 6, 6] := by
  decide +kernel

/-- The residual program agrees: the sign registers of rows pass only for the fiber point. -/
theorem rows_signs :
    (∀ r ∈ Prog.zeroRegs 4 7 3, 0 ≤ (Prog.run [4, 2, 2, 4, 12, 6, 6]
      (Prog.rowsOps (Prog.aAt table2x2) 4 4 7 3)).getD r 0) ∧
    ¬ (∀ r ∈ Prog.zeroRegs 4 7 3, 0 ≤ (Prog.run [4, 2, 3, 3, 12, 6, 6]
      (Prog.rowsOps (Prog.aAt table2x2) 4 4 7 3)).getD r 0) := by
  decide +kernel

/-! ## The machine enumerator -/

/-- The widening offsets `-R, …, R+1`. -/
theorem offs_one : Impl.offs 1 = [-1, 0, 1, 2] := by decide +kernel

/-- Each element paired with its predecessors (the dedup order). -/
theorem withPrev_three : Impl.withPrev [1, 2, 3] = [([], 1), ([1], 2), ([1, 2], 3)] := by
  decide +kernel

/-- The dedup filter keeps the first accepted copy of each key. -/
theorem outS_dedup : Impl.outS (fun n : ℕ => n ≠ 3) (fun n => n % 4) (fun _ => False)
    [1, 5, 3, 2, 6] = [1, 2] := by
  simp [Impl.outS, Impl.withPrev]

/-- Proposition 9.1 on the bit machine for the 2×2 table and the integer hole, with no
hypothesis. -/
example : AllModes (bitMachine 3 4) table2x2 weights2x2 := allModes_bitMachine _ _
example (w : RatWeights 3) : AllModes (bitMachine 2 3) holeModel w := allModes_bitMachine _ _

/-- On the integer hole (1,1) the enumerator writes the empty list. -/
theorem hole_machine_empty (w : RatWeights 3) : ∃ p : Cmd, ∃ t,
    ((bitMachine 2 3).enumerate p holeRHS).leaf [] = some t ∧ t.output = [] := by
  obtain ⟨p, B, h⟩ := allModes_empty holeModel w
  obtain ⟨t, h1, -, -, -, h5⟩ := h holeRHS
  exact ⟨p, t, h1, h5.mpr hole_empty⟩

/-! ## Connection checks 09 → 18 on the machine output -/

/-- Machine output when the fiber is empty. -/
theorem machine_nil {s m : ℕ} (M : Model s m) (w : RatWeights m) (b : RHS s)
    (h : M.fiber b = ∅) : ∃ p : Cmd, ∃ t,
      ((bitMachine s m).enumerate p b).leaf [] = some t ∧ t.output = [] := by
  obtain ⟨p, B, hp⟩ := allModes_empty M w
  obtain ⟨t, h1, -, -, -, h5⟩ := hp b
  exact ⟨p, t, h1, h5.mpr h⟩

/-- Machine output when the fiber is one point. -/
theorem machine_single {s m : ℕ} (M : Model s m) (w : RatWeights m) (b : RHS s) (x : Point m)
    (h : M.fiber b = {x}) : ∃ p : Cmd, ∃ t,
      ((bitMachine s m).enumerate p b).leaf [] = some t ∧ t.output = [x] := by
  obtain ⟨p, B, hp⟩ := allModes_bitMachine M w
  obtain ⟨t, h1, -, h3, h4⟩ := hp b
  refine ⟨p, t, h1, ?_⟩
  have hm : ∀ y, y ∈ t.output ↔ y = x := fun y => by
    rw [h4]
    constructor
    · intro hy; simpa [h] using hy.1
    · rintro rfl; exact ⟨by simp [h], fun z hz => by simp [h] at hz; rw [hz]⟩
  match ho : t.output, h3 with
  | [], _ => exact absurd ((hm x).mpr rfl) (by simp [ho])
  | a :: l, hn =>
    have ha : a = x := (hm a).mp (by simp [ho])
    cases l with
    | nil => rw [ha]
    | cons c l =>
      have hc : c = x := (hm c).mp (by simp [ho])
      simp [ha, hc] at hn

/-- Rows (1,1),(1,1): the redundant rows are inconsistent for b = (1,2). -/
def twiceModel : Model 2 2 := ⟨!![1, 1; 1, 1], 0, by decide⟩

/-- Rows (1,1,1),(0,1,2). -/
def pathModel : Model 2 3 := ⟨!![1, 1, 1; 0, 1, 2], 0, by decide⟩

theorem check_fibers :
    twiceModel.fiber ![1, 2] = ∅ ∧
    pathModel.fiber ![-1, 0] = ∅ ∧
    pathModel.fiber ![0, 0] = {0} ∧
    pathModel.active ![2, 0] = {0} ∧ pathModel.fiber ![2, 0] = {![2, 0, 0]} ∧
    holeModel.active ![1, 2] = Finset.univ ∧ holeModel.fiber ![1, 2] = {![0, 1, 0]} := by
  decide +kernel

/-- The face of the hole model at b = (1,2) has positive dimension. -/
theorem hole_twelve_dim (F : Face holeModel ![1, 2]) : 0 < F.dim := by
  rw [dim_eq, Model.face_unique F, check_fibers.2.2.2.2.2.1, dimOf]
  have := Matrix.rank_le_card_height
    (Matrix.of fun i (j : ↥(Finset.univ : Finset (Fin 3))) => (holeModel.A i j.val : ℝ))
  simp only [Fintype.card_fin] at this
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

/-- Inconsistent redundant rows, a negative total, and the integer hole: empty output. -/
example (w : RatWeights 2) : ∃ p : Cmd, ∃ t,
    ((bitMachine 2 2).enumerate p ![1, 2]).leaf [] = some t ∧ t.output = [] :=
  machine_nil twiceModel w _ check_fibers.1
example (w : RatWeights 3) : ∃ p : Cmd, ∃ t,
    ((bitMachine 2 3).enumerate p ![-1, 0]).leaf [] = some t ∧ t.output = [] :=
  machine_nil pathModel w _ check_fibers.2.1

/-- Total zero (`N = 0`): the origin alone. -/
example (w : RatWeights 3) : ∃ p : Cmd, ∃ t,
    ((bitMachine 2 3).enumerate p ![0, 0]).leaf [] = some t ∧ t.output = [0] :=
  machine_single pathModel w _ _ check_fibers.2.2.1

/-- Forced zeros: the support is `{0}` and the output is `(2,0,0)`. -/
example (w : RatWeights 3) : ∃ p : Cmd, ∃ t,
    ((bitMachine 2 3).enumerate p ![2, 0]).leaf [] = some t ∧ t.output = [![2, 0, 0]] :=
  machine_single pathModel w _ _ check_fibers.2.2.2.2.1

/-- Positive dimension (`hole_twelve_dim`) but a single integer point `(0,1,0)`. -/
example (w : RatWeights 3) : ∃ p : Cmd, ∃ t,
    ((bitMachine 2 3).enumerate p ![1, 2]).leaf [] = some t ∧ t.output = [![0, 1, 0]] :=
  machine_single holeModel w _ _ check_fibers.2.2.2.2.2.2

end EntropyFiber.Test.ModesTest
