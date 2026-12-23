module
public import EntropyFiber.WidthCost
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section
namespace EntropyFiber.Test.WidthCost
open EntropyFiber EntropyFiber.WidthCost

def unit (m : ℕ) : RatWeights m := ⟨fun _ => 1, fun _ => one_pos⟩

theorem mult_one : Ray.multExp 1 = 6 := by
  rw [Ray.multExp, show 32 * (1 + 1) = 2 ^ 6 by norm_num, Nat.clog_pow _ _ one_lt_two]

/-! ## Chapter 11.14: layers (255,255,1) with unit weights -/

def strip : Point 12 := ![255,255,255,255, 255,255,255,255, 1,1,1,1]
def diagonal : Move 12 := ![1,-1,-1,1, -1,1,1,-1, 0,0,0,0]
def horizontal : Move 12 := ![1,-1,-1,1, 0,0,0,0, -1,1,1,-1]
/-- Transfer between the second large layer and the small layer. -/
def lower : Move 12 := ![0,0,0,0, 1,-1,-1,1, -1,1,1,-1]

/-- `ρ = (255/256)^4` from the fixed products: `P = 255^4`, `Q = 256^4`. -/
theorem diagonal_products :
    numP (unit 12) diagonal strip = 255 ^ 4 ∧ denQ (unit 12) diagonal strip = 256 ^ 4 := by
  decide

/-- `ρ = (255/256)^2/4`: `P = 255^2`, `Q = 4 · 256^2`. -/
theorem horizontal_products :
    numP (unit 12) horizontal strip = 255 ^ 2 ∧
      denQ (unit 12) horizontal strip = 4 * 256 ^ 2 := by
  decide

theorem diagonal_rho : Ray.rho (unit 12).toReal strip diagonal = (255 / 256) ^ 4 := by
  rw [rho_eq, diagonal_products.1, diagonal_products.2]; norm_num

/-- The leading bit of `M = 256` gives `T = 16`. -/
theorem diagonal_count : (minE (cells diagonal)).val (ys strip) + 1 = 256 := by decide

/-- The compiled expression returns the width of Chapter 11.14 without any search. -/
theorem diagonal_width : (widthE (unit 12) diagonal 1).val (ys strip) = 1024 := by decide

theorem horizontal_width : (widthE (unit 12) horizontal 1).val (ys strip) = 64 := by decide

theorem lower_width : (widthE (unit 12) lower 1).val (ys strip) = 64 := by decide

/-- The same number through the proved identity with ticket 21. -/
theorem diagonal_widthExp : Ray.widthExp (unit 12).toReal strip diagonal 1 = 10 := by
  have h := widthE_val (unit 12) 1 strip (g := diagonal) (by decide)
    (by rw [diagonal_rho]; norm_num)
  rw [diagonal_width] at h
  have h3 : (2 : ℕ) ^ Ray.widthExp (unit 12).toReal strip diagonal 1 = 2 ^ 10 := by
    exact_mod_cast (h.symm.trans (by norm_num : (1024 : ℤ) = 2 ^ 10))
  exact Nat.pow_right_injective le_rfl h3

/-! ## Chapter 11.15: label weights and `W` for six sectors -/

def neg (g : Move 12) : Move 12 := fun h => -g h

/-- Four sectors with one diagonal ray, two with two short rays. -/
def sectors : Table 12 :=
  [[diagonal, horizontal], [diagonal, neg lower], [neg diagonal, neg horizontal],
    [neg diagonal, lower], [horizontal, lower], [neg horizontal, neg lower]]

/-- All widths, `V_j = 65536` or `4096`, and `W = 4 · 270336 = 1081344`. -/
theorem sectors_values :
    (exprs (unit 12) 1 2 sectors).map (Expr.val (ys strip)) =
      [1024, 64, 1024, 64, 1024, 64, 1024, 64, 64, 64, 64, 64,
        65536, 65536, 65536, 65536, 4096, 4096, 1081344] := by
  decide

/-! ## Rational weights, ties and blocked rays -/

/-- Chapter 9.14: weight two on the first cell. -/
def twoW : RatWeights 4 := ⟨![2, 1, 1, 1], by intro i; fin_cases i <;> norm_num⟩

def swap4 : Move 4 := ![1, -1, -1, 1]

/-- At `t = 4` the one-step ratio is `8/25`. -/
theorem table_products : numP twoW swap4 ![4, 2, 2, 4] = 8 ∧ denQ twoW swap4 ![4, 2, 2, 4] = 25 := by
  decide

theorem table_rho : Ray.rho twoW.toReal ![4, 2, 2, 4] swap4 = 8 / 25 := by
  rw [rho_eq, table_products.1, table_products.2]; norm_num

/-- A fractional weight keeps numerator and denominator apart: weight 1/3 on cell 0. -/
def third : ℚ := ⟨1, 3, by decide, by decide⟩

theorem third_eq : third = 1 / 3 := by
  rw [third, Rat.mk_eq_divInt, Rat.divInt_eq_div]; norm_num

def thirdW : RatWeights 2 := ⟨![third, 1], by intro i; fin_cases i <;> simp [third_eq]⟩

theorem third_products :
    numP thirdW ![-1, 1] ![5, 7] = 3 * 5 ∧ denQ thirdW ![-1, 1] ![5, 7] = 8 := by
  decide

def swap : Move 2 := ![-1, 1]

/-- The tie (16,15) → (15,16): `ρ = 1`, so `s = T = 4` and the width is 256. -/
theorem tie_products : numP (unit 2) swap ![16, 15] = 16 ∧ denQ (unit 2) swap ![16, 15] = 16 := by
  decide

theorem tie_width : (widthE (unit 2) swap 1).val (ys ![16, 15]) = 256 := by decide

/-- The blocked ray from (0,2): the product contains the factor `0 - 0`, so `P = 0`,
`ρ = 0`, `s = 1` and the width is `D₀ = 64`. -/
theorem blocked_products : numP (unit 2) swap ![0, 2] = 0 := by decide

theorem blocked_width : (widthE (unit 2) swap 1).val (ys ![0, 2]) = 64 := by decide

/-! ## Rounding by one comparison, including equality -/

theorem scale_exact : (if 8 ≤ 2 ^ (Nat.size 8 - Nat.size 1) * 1 then Nat.size 8 - Nat.size 1
    else Nat.size 8 - Nat.size 1 + 1) = 3 := by decide

theorem scale_up : (if 9 ≤ 2 ^ (Nat.size 9 - Nat.size 1) * 1 then Nat.size 9 - Nat.size 1
    else Nat.size 9 - Nat.size 1 + 1) = 4 := by decide

theorem scale_below : (if 3 ≤ 2 ^ (Nat.size 3 - Nat.size 5) * 5 then Nat.size 3 - Nat.size 5
    else Nat.size 3 - Nat.size 5 + 1) = 0 := by decide

/-! ## Axiom audit: every declaration of WidthCost and every test -/

#print axioms EntropyFiber.WidthCost.len
#print axioms EntropyFiber.WidthCost.one_le_len
#print axioms EntropyFiber.WidthCost.length_intBits_len
#print axioms EntropyFiber.WidthCost.length_natBits_len
#print axioms EntropyFiber.WidthCost.get
#print axioms EntropyFiber.WidthCost.get_append
#print axioms EntropyFiber.WidthCost.get_append_right
#print axioms EntropyFiber.WidthCost.Op.eval
#print axioms EntropyFiber.WidthCost.Op.Wf
#print axioms EntropyFiber.WidthCost.run
#print axioms EntropyFiber.WidthCost.Wf
#print axioms EntropyFiber.WidthCost.run_append
#print axioms EntropyFiber.WidthCost.length_run
#print axioms EntropyFiber.WidthCost.run_prefix
#print axioms EntropyFiber.WidthCost.wf_append
#print axioms EntropyFiber.WidthCost.frame
#print axioms EntropyFiber.WidthCost.frame_lt
#print axioms EntropyFiber.WidthCost.frame_ge
#print axioms EntropyFiber.WidthCost.frame_snoc
#print axioms EntropyFiber.WidthCost.pushList
#print axioms EntropyFiber.WidthCost.pushList_runs
#print axioms EntropyFiber.WidthCost.mulBudget
#print axioms EntropyFiber.WidthCost.mulTime
#print axioms EntropyFiber.WidthCost.mulTime_spec
#print axioms EntropyFiber.WidthCost.selCmd
#print axioms EntropyFiber.WidthCost.halfCmd
#print axioms EntropyFiber.WidthCost.gapCmd
#print axioms EntropyFiber.WidthCost.Op.cmd
#print axioms EntropyFiber.WidthCost.Op.time
#print axioms EntropyFiber.WidthCost.natBits_ne_nil
#print axioms EntropyFiber.WidthCost.sel_runs
#print axioms EntropyFiber.WidthCost.half_runs
#print axioms EntropyFiber.WidthCost.gap_runs
#print axioms EntropyFiber.WidthCost.Op.runs
#print axioms EntropyFiber.WidthCost.compile
#print axioms EntropyFiber.WidthCost.progTime
#print axioms EntropyFiber.WidthCost.progTime_append
#print axioms EntropyFiber.WidthCost.compile_runs
#print axioms EntropyFiber.WidthCost.Expr.val
#print axioms EntropyFiber.WidthCost.Expr.Vars
#print axioms EntropyFiber.WidthCost.Expr.Small
#print axioms EntropyFiber.WidthCost.Expr.ops
#print axioms EntropyFiber.WidthCost.Expr.coef
#print axioms EntropyFiber.WidthCost.Expr.nodes
#print axioms EntropyFiber.WidthCost.Expr.size
#print axioms EntropyFiber.WidthCost.Expr.one_le_coef
#print axioms EntropyFiber.WidthCost.Expr.val_append
#print axioms EntropyFiber.WidthCost.Expr.vars_mono
#print axioms EntropyFiber.WidthCost.Expr.small_append
#print axioms EntropyFiber.WidthCost.Expr.len_add
#print axioms EntropyFiber.WidthCost.Expr.len_sub
#print axioms EntropyFiber.WidthCost.Expr.len_mul
#print axioms EntropyFiber.WidthCost.Expr.len_pow
#print axioms EntropyFiber.WidthCost.Expr.len_val
#print axioms EntropyFiber.WidthCost.Expr.opBudget
#print axioms EntropyFiber.WidthCost.Expr.time_le_add
#print axioms EntropyFiber.WidthCost.Expr.time_le_mul
#print axioms EntropyFiber.WidthCost.Expr.time_le_linear
#print axioms EntropyFiber.WidthCost.Expr.Spec
#print axioms EntropyFiber.WidthCost.Expr.progTime_single
#print axioms EntropyFiber.WidthCost.Expr.soft_le_coef
#print axioms EntropyFiber.WidthCost.Expr.spec_bin
#print axioms EntropyFiber.WidthCost.Expr.spec
#print axioms EntropyFiber.WidthCost.Expr.small_of
#print axioms EntropyFiber.WidthCost.opsAll
#print axioms EntropyFiber.WidthCost.opsAll_spec
#print axioms EntropyFiber.WidthCost.soft_linear
#print axioms EntropyFiber.WidthCost.program
#print axioms EntropyFiber.WidthCost.outputs
#print axioms EntropyFiber.WidthCost.program_spec
#print axioms EntropyFiber.WidthCost.ys
#print axioms EntropyFiber.WidthCost.length_ys
#print axioms EntropyFiber.WidthCost.get_ys
#print axioms EntropyFiber.WidthCost.num
#print axioms EntropyFiber.WidthCost.den
#print axioms EntropyFiber.WidthCost.num_pos
#print axioms EntropyFiber.WidthCost.den_pos
#print axioms EntropyFiber.WidthCost.weight_eq
#print axioms EntropyFiber.WidthCost.descE
#print axioms EntropyFiber.WidthCost.ascE
#print axioms EntropyFiber.WidthCost.descE_val
#print axioms EntropyFiber.WidthCost.ascE_val
#print axioms EntropyFiber.WidthCost.descE_vars
#print axioms EntropyFiber.WidthCost.ascE_vars
#print axioms EntropyFiber.WidthCost.numN
#print axioms EntropyFiber.WidthCost.denN
#print axioms EntropyFiber.WidthCost.numE
#print axioms EntropyFiber.WidthCost.denE
#print axioms EntropyFiber.WidthCost.numE_val
#print axioms EntropyFiber.WidthCost.denE_val
#print axioms EntropyFiber.WidthCost.numE_vars
#print axioms EntropyFiber.WidthCost.denE_vars
#print axioms EntropyFiber.WidthCost.prodE
#print axioms EntropyFiber.WidthCost.prodE_val
#print axioms EntropyFiber.WidthCost.prodE_vars
#print axioms EntropyFiber.WidthCost.numP
#print axioms EntropyFiber.WidthCost.denQ
#print axioms EntropyFiber.WidthCost.numPE
#print axioms EntropyFiber.WidthCost.denQE
#print axioms EntropyFiber.WidthCost.numPE_val
#print axioms EntropyFiber.WidthCost.denQE_val
#print axioms EntropyFiber.WidthCost.denQ_pos
#print axioms EntropyFiber.WidthCost.cell_ratio
#print axioms EntropyFiber.WidthCost.rho_eq
#print axioms EntropyFiber.WidthCost.num_le_den
#print axioms EntropyFiber.WidthCost.minE
#print axioms EntropyFiber.WidthCost.minE_spec
#print axioms EntropyFiber.WidthCost.minE_vars
#print axioms EntropyFiber.WidthCost.cells
#print axioms EntropyFiber.WidthCost.mem_cells
#print axioms EntropyFiber.WidthCost.minE_count
#print axioms EntropyFiber.WidthCost.log_eq_size
#print axioms EntropyFiber.WidthCost.len_natCast
#print axioms EntropyFiber.WidthCost.two_pow_size_le
#print axioms EntropyFiber.WidthCost.scale_eq
#print axioms EntropyFiber.WidthCost.widthE
#print axioms EntropyFiber.WidthCost.widthE_vars
#print axioms EntropyFiber.WidthCost.scale_iff
#print axioms EntropyFiber.WidthCost.widthE_val
#print axioms EntropyFiber.WidthCost.Table
#print axioms EntropyFiber.WidthCost.table
#print axioms EntropyFiber.WidthCost.labelE
#print axioms EntropyFiber.WidthCost.sumE
#print axioms EntropyFiber.WidthCost.sumE_val
#print axioms EntropyFiber.WidthCost.sumE_vars
#print axioms EntropyFiber.WidthCost.totalE
#print axioms EntropyFiber.WidthCost.exprs
#print axioms EntropyFiber.WidthCost.widthProgram
#print axioms EntropyFiber.WidthCost.widthOutputs
#print axioms EntropyFiber.WidthCost.labelE_vars
#print axioms EntropyFiber.WidthCost.exprs_vars
#print axioms EntropyFiber.WidthCost.frame_ys
#print axioms EntropyFiber.WidthCost.len_le_input
#print axioms EntropyFiber.WidthCost.widthVals
#print axioms EntropyFiber.WidthCost.volume
#print axioms EntropyFiber.WidthCost.exprs_val
#print axioms EntropyFiber.WidthCost.widths_compute
#print axioms mult_one
#print axioms diagonal_products
#print axioms horizontal_products
#print axioms diagonal_rho
#print axioms diagonal_count
#print axioms diagonal_width
#print axioms horizontal_width
#print axioms lower_width
#print axioms diagonal_widthExp
#print axioms sectors_values
#print axioms table_products
#print axioms table_rho
#print axioms third_eq
#print axioms third_products
#print axioms tie_products
#print axioms tie_width
#print axioms blocked_products
#print axioms blocked_width
#print axioms scale_exact
#print axioms scale_up
#print axioms scale_below

end EntropyFiber.Test.WidthCost
