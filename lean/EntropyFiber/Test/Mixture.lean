module
public import EntropyFiber.Mixture
import Mathlib.Tactic.NormNum

@[expose] public section
namespace EntropyFiber.Test.Mixture
open EntropyFiber EntropyFiber.Mixture
open scoped ENNReal

/-! ## One label, two axes, widths 2, b₀ = r₀ = 1, P = 0 -/

/-- J = 1, d = 2, n_{0i} = 2, b₀ = 1, r₀ = 1, P = 0. -/
def ex : Setup := ⟨1, 2, fun _ _ => 1, 1, 1, 0⟩

def j0 : Fin ex.J := ⟨0, by decide⟩
def i0 : Fin ex.d := ⟨0, by decide⟩
def i1 : Fin ex.d := ⟨1, by decide⟩

/-- Every head height is u = 2 · 2^(-1) = 1. -/
def full : ex.HIdx → ℕ := fun _ => 2

/-- Every head height is zero: all head rectangles are removed. -/
def empty : ex.HIdx → ℕ := fun _ => 0

/-- Four head rectangles (one block, four prefixes) and two tail components. -/
theorem card_ex : Fintype.card ex.Comp = 6 := by decide

theorem card_ex_bound : Fintype.card ex.Comp ≤ 1 * (1 ^ 2 * 2 ^ (2 * 1)) + 1 * 2 := ex.card_comp

theorem S_ex : ex.S = 3 := rfl

/-- Tail weights 2^(S+d−b₀(i+1)) V_j D^i with V = 4, D = 1. -/
theorem wt_tail : ex.wt full (.inr (j0, i0)) = 64 ∧ ex.wt full (.inr (j0, i1)) = 32 := by decide

/-- A head rectangle: 2^(d b₀ − K) · num · |Q| = 4 · 2 · 1. -/
theorem wt_head (x : ex.HIdx) : ex.wt full (.inl x) = 8 := by
  revert x; decide

/-- With all heights one the weights add up to 2^S W = 8 · 16. -/
theorem sum_wt : ∑ c, ex.wt full c = 128 := by decide

theorem cw_pos_ex : 0 < Choice.total (ex.cw full) := by
  rw [Setup.total_cw, sum_wt]; norm_num

/-- W′ = W = 16 when every height is one. -/
theorem total_ex : ex.total full = 16 := by
  have h := ex.total_cw_eq full
  rw [Setup.total_cw, sum_wt, S_ex] at h
  have h8 : (2 : ℝ≥0∞) ^ 3 = 8 := by norm_num
  rw [h8] at h
  have : (128 : ℝ≥0∞) = 8 * 16 := by norm_num
  push_cast at h
  rw [this] at h
  exact ((ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h).symm

theorem tsum_env_ex : ∑' p, ex.env full p = 16 := by
  rw [Setup.tsum_env (by decide) cw_pos_ex, total_ex]

/-- Each labeled point has probability e′/16. -/
theorem pointLaw_ex (p : ex.Pt) : ex.pointLaw full p = ex.env full p / 16 := by
  rw [Setup.pointLaw_eq (by decide) cw_pos_ex, total_ex]

/-- With all heights zero only the tail remains: the weights add up to 64 + 32. -/
theorem sum_wt_empty : ∑ c, ex.wt empty c = 96 := by decide

/-- A head point then has probability zero. -/
theorem pointLaw_empty_head (a : ex.Addr j0) :
    ex.pointLaw empty ⟨j0, (fun _ => 0, a)⟩ = 0 := by
  have hT : 0 < Choice.total (ex.cw empty) := by rw [Setup.total_cw, sum_wt_empty]; norm_num
  rw [Setup.pointLaw_eq (by decide) hT]
  have h : ex.InHead (fun _ => 0) := fun _ => Nat.zero_lt_one
  simp [Setup.env, h, Setup.u, empty]

/-! ## Weight formation: 2^(d r₀) = 4 times the weights, zero on missing prefixes -/

/-- Rounding inside the program, P = 0: ⌈a / (128 c)⌉ on the grid {0, 1, 2}. -/
theorem rd_values : Form.rd 0 129 1 = 2 ∧ Form.rd 0 128 1 = 1 ∧ Form.rd 0 0 1 = 0 ∧
    Form.rd 0 256 2 = 1 ∧ Form.rd 0 257 2 = 2 := by decide

/-- The formed tail weights are 4 · 64 and 4 · 32. -/
theorem fw_tail : Form.fw 1 2 1 1 0 (Form.widths ex) (Form.pad ex fun _ => (129, 1)) (.inr (j0, i0)) = 256 ∧
    Form.fw 1 2 1 1 0 (Form.widths ex) (Form.pad ex fun _ => (129, 1)) (.inr (j0, i1)) = 128 := by decide

/-- The formed weights add up to 4 · 128. -/
theorem sum_fw : ∑ v, Form.fw 1 2 1 1 0 (Form.widths ex) (Form.pad ex fun _ => (129, 1)) v = 512 := by decide

/-- One axis of exponent 0 (width 1) and r₀ = 1: the prefix 1 does not exist and gets weight 0. -/
def short : Setup := ⟨1, 1, fun _ _ => 0, 1, 1, 0⟩

theorem fw_missing :
    Form.fw 1 1 1 1 0 (Form.widths short) (Form.pad short fun _ => (129, 1))
      (.inl (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩)) = 0 ∧
    Form.fw 1 1 1 1 0 (Form.widths short) (Form.pad short fun _ => (129, 1))
      (.inl (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)) = 8 := by decide

/-- One axis of exponent 2, r₀ = 1: the rectangle with block index 0 and prefix 0 is open, and
the program uses the numerator 2^(P+1) = 2 whatever the input. -/
def wide : Setup := ⟨1, 1, fun _ _ => 2, 1, 1, 0⟩

theorem fw_open :
    Form.fw 1 1 1 1 0 (Form.widths wide) (fun _ => (0, 1))
      (.inl (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)) = 16 ∧
    Form.fw 1 1 1 1 0 (Form.widths wide) (fun _ => (0, 1))
      (.inl (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩)) = 0 := by decide

/-! ## Section 15.5: heights 1/2 and 1/8 give selection masses four to one -/

/-- One axis of width 2, b₀ = r₀ = 1, P = 2: two singleton rectangles in the block t = 0. -/
def ex2 : Setup := ⟨1, 1, fun _ _ => 1, 1, 1, 2⟩

def k0 : Fin ex2.J := ⟨0, by decide⟩
def a0 : Fin ex2.d := ⟨0, by decide⟩
def low : ex2.HIdx := ⟨k0, (fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨0, Nat.two_pow_pos _⟩)⟩
def high : ex2.HIdx :=
  ⟨k0, (fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨1, show 1 < 2 ^ min 1 1 by decide⟩)⟩

/-- u = 4/8 = 1/2 on the prefix 0 and u = 1/8 on the prefix 1. -/
def halfEighth : ex2.HIdx → ℕ := fun x => if (x.2.2 a0 : ℕ) = 0 then 4 else 1

theorem ratio_four : ex2.wt halfEighth (.inl low) = 8 ∧ ex2.wt halfEighth (.inl high) = 2 := by
  decide

/-! ## The truncated geometric law -/

/-- Pr(t = s | t < 3) ∝ 4 : 2 : 1, total 7 = 2^3 − 1. -/
theorem truncW_three : (truncW 3 0, truncW 3 1, truncW 3 2) = (4, 2, 1) ∧
    Choice.total (truncW 3) = 7 := by decide

theorem truncLaw_zero : truncLaw 3 0 = 2⁻¹ * 8 / 7 := by
  simp [truncLaw]; norm_num

theorem truncLaw_out : truncLaw 3 3 = 0 := by simp [truncLaw]

theorem shiftLaw_below : shiftLaw 2 1 = 0 := by simp [shiftLaw]

/-! ## Axioms -/

/-! ## Preparation command: register maps -/

/-- Relocation: inputs 0, 1, 2 to 5, 6, 7; scratch 3, 4 to 10, 11. -/
theorem reloc_values : (List.range 5).map (Prep.reloc 3 10 (· + 5)) = [5, 6, 7, 10, 11] := by
  decide

/-- Corner call k = 1 of N = 3 with m = 1 (output base 5), first program ending at register 50:
mode register 0 stays, block registers 1 … 4 come from `val`, the outputs go to 52 and 53, the
scratch from 56 on. -/
theorem callMap_values :
    (List.range 8).map (Prep.callMap 1 (fun r => if r < 1 then r else r + 100) 50 3 1) =
      [0, 101, 102, 103, 104, 52, 53, 56] := by decide

/-- The pairs (lo, hi) of the first two calls, in order. -/
theorem results_values : Prep.results (fun k => (k : ℤ)) (fun k => -(k : ℤ) - 1) 2 = [0, -1, 1, -2] := by
  decide

/-- The upper numerator of call k sits at register |V| + 2k + 1. -/
theorem get_results_value :
    WidthCost.get ([7, 7, 7] ++ Prep.results (fun k => (k : ℤ)) (fun k => (10 * k : ℤ)) 3) (3 + 2 * 2 + 1) =
      20 := by decide

/-- v ≤ P + 3 + d (b₀ + 2^r₀): with P = 2, b₀ = 3, r₀ = 1, d = 2 it is 15. -/
theorem vMax_value : Prep.vMax ⟨3, 1, 2⟩ 2 = 15 := rfl

/-- The tail draws on machine commands: truncated draws by `chooseCmd` before the axis i,
b₀ plus a geometric variable at i, geometric variables after i. -/
theorem axisAct_branches : Setup.axisAct 3 1 0 = Setup.truncAct 3 ∧
    Setup.axisAct 3 1 1 = Mixture.shifted 3 ∧ Setup.axisAct 3 1 2 = Choice.geo := by
  simp [Setup.axisAct]

#print axioms EntropyFiber.Mixture.weight_pure
#print axioms EntropyFiber.Mixture.hasLaw_pure
#print axioms EntropyFiber.Mixture.hasLaw_mapOut
#print axioms EntropyFiber.Mixture.hasLaw_geo
#print axioms EntropyFiber.Mixture.weight_finsum
#print axioms EntropyFiber.Mixture.hasLaw_choice
#print axioms EntropyFiber.Mixture.hasLaw_seq
#print axioms EntropyFiber.Mixture.Setup.prefix_lt
#print axioms EntropyFiber.Mixture.Setup.hK_le
#print axioms EntropyFiber.Mixture.Setup.two_mul_inv
#print axioms EntropyFiber.Mixture.Setup.wt_eq
#print axioms EntropyFiber.Mixture.sum_range_two_pow
#print axioms EntropyFiber.Mixture.total_truncW
#print axioms EntropyFiber.Mixture.total_truncW_pos
#print axioms EntropyFiber.Mixture.hasLaw_trunc
#print axioms EntropyFiber.Mixture.hasLaw_shifted
#print axioms EntropyFiber.Mixture.hasLaw_axis
#print axioms EntropyFiber.Mixture.axisLaw_ne_zero
#print axioms EntropyFiber.Mixture.weight_tsum'
#print axioms EntropyFiber.Mixture.total_choice
#print axioms EntropyFiber.Mixture.total_geo
#print axioms EntropyFiber.Mixture.total_axis
#print axioms EntropyFiber.Mixture.total_seq
#print axioms EntropyFiber.Mixture.seq_exp
#print axioms EntropyFiber.Mixture.one_le_base
#print axioms EntropyFiber.Mixture.axis_exp
#print axioms EntropyFiber.Mixture.weight_one_le
#print axioms EntropyFiber.Mixture.work_bind
#print axioms EntropyFiber.Mixture.work_mapOut
#print axioms EntropyFiber.Mixture.work_seq
#print axioms EntropyFiber.Mixture.work_geo
#print axioms EntropyFiber.Mixture.work_axis
#print axioms EntropyFiber.Mixture.Setup.total_cw
#print axioms EntropyFiber.Mixture.Setup.total_cw_eq
#print axioms EntropyFiber.Mixture.Setup.hasLaw_choiceRun
#print axioms EntropyFiber.Mixture.Setup.weight_sampler
#print axioms EntropyFiber.Mixture.Setup.weight_tail
#print axioms EntropyFiber.Mixture.Setup.mem_head_iff
#print axioms EntropyFiber.Mixture.Setup.tail_support
#print axioms EntropyFiber.Mixture.Setup.D_pos
#print axioms EntropyFiber.Mixture.Setup.tail_prod
#print axioms EntropyFiber.Mixture.Setup.mass_tail_mul
#print axioms EntropyFiber.Mixture.Setup.term_tail
#print axioms EntropyFiber.Mixture.Setup.first_exit
#print axioms EntropyFiber.Mixture.Setup.pointLaw_eq
#print axioms EntropyFiber.Mixture.Setup.card_prefix
#print axioms EntropyFiber.Mixture.Setup.card_pre
#print axioms EntropyFiber.Mixture.Setup.free_pos
#print axioms EntropyFiber.Mixture.Setup.V_pos
#print axioms EntropyFiber.Mixture.Setup.card_addr
#print axioms EntropyFiber.Mixture.Setup.box_sum
#print axioms EntropyFiber.Mixture.Setup.total_sampler
#print axioms EntropyFiber.Mixture.Setup.sum_pointLaw
#print axioms EntropyFiber.Mixture.Setup.total_pos
#print axioms EntropyFiber.Mixture.Setup.total_ne_top
#print axioms EntropyFiber.Mixture.Setup.tsum_env
#print axioms EntropyFiber.Mixture.Setup.card_comp
#print axioms EntropyFiber.Mixture.Setup.choice_bits
#print axioms EntropyFiber.Mixture.Setup.choice_time
#print axioms EntropyFiber.Mixture.Setup.expBound_ne_top
#print axioms EntropyFiber.Mixture.Setup.comp_exp
#print axioms EntropyFiber.Mixture.Setup.sampler_exp
#print axioms EntropyFiber.Mixture.Setup.sampler_moment
#print axioms EntropyFiber.Mixture.Setup.free_le_V
#print axioms EntropyFiber.Mixture.Setup.wt_le
#print axioms EntropyFiber.Mixture.Setup.len_cw
#print axioms EntropyFiber.Mixture.Setup.cw_pos
#print axioms EntropyFiber.Mixture.Setup.sampler_work
#print axioms EntropyFiber.Mixture.Setup.choice_work
#print axioms EntropyFiber.Mixture.Setup.run_leaf_cost
#print axioms EntropyFiber.Mixture.Setup.actual_weight
#print axioms EntropyFiber.Mixture.Setup.choiceAct_weight
#print axioms EntropyFiber.Mixture.Setup.samplerAct_weight
#print axioms EntropyFiber.Mixture.Setup.hasLaw_choiceAct
#print axioms EntropyFiber.Mixture.Setup.pointLaw_act
#print axioms EntropyFiber.Mixture.Setup.choiceAct_bits
#print axioms EntropyFiber.Mixture.Setup.choiceAct_time
#print axioms EntropyFiber.Mixture.Setup.samplerAct_exp
#print axioms EntropyFiber.Mixture.Setup.samplerAct_moment
#print axioms EntropyFiber.Mixture.Setup.samplerAct_work
#print axioms EntropyFiber.Mixture.Setup.truncAct_weight
#print axioms EntropyFiber.Mixture.Setup.axisAct_weight
#print axioms EntropyFiber.Mixture.Setup.seq_weight_congr
#print axioms EntropyFiber.Mixture.Setup.compRunM_weight
#print axioms EntropyFiber.Mixture.Setup.samplerM_weight
#print axioms EntropyFiber.Mixture.Setup.work_truncAct
#print axioms EntropyFiber.Mixture.Setup.total_axisAct
#print axioms EntropyFiber.Mixture.Setup.work_axisAct
#print axioms EntropyFiber.Mixture.Setup.samplerM_work
#print axioms EntropyFiber.Mixture.Setup.samplerM_exp
#print axioms EntropyFiber.Mixture.Setup.samplerM_moment
#print axioms EntropyFiber.Mixture.Form.ifT
#print axioms EntropyFiber.Mixture.Form.ifF
#print axioms EntropyFiber.Mixture.Form.length_inputs
#print axioms EntropyFiber.Mixture.Form.widthIdx_lt
#print axioms EntropyFiber.Mixture.Form.get_ofFn
#print axioms EntropyFiber.Mixture.Form.get_width
#print axioms EntropyFiber.Mixture.Form.get_num
#print axioms EntropyFiber.Mixture.Form.get_c
#print axioms EntropyFiber.Mixture.Form.maxE_val
#print axioms EntropyFiber.Mixture.Form.sumE_val
#print axioms EntropyFiber.Mixture.Form.validE_val
#print axioms EntropyFiber.Mixture.Form.gateE_val
#print axioms EntropyFiber.Mixture.Form.roundE_val
#print axioms EntropyFiber.Mixture.Form.numE_val
#print axioms EntropyFiber.Mixture.Form.expr_val
#print axioms EntropyFiber.Mixture.Form.sumE_vars
#print axioms EntropyFiber.Mixture.Form.expr_vars
#print axioms EntropyFiber.Mixture.Form.form_exec
#print axioms EntropyFiber.Mixture.Form.valid_emb
#print axioms EntropyFiber.Mixture.Form.toH_emb
#print axioms EntropyFiber.Mixture.Form.emb_injective
#print axioms EntropyFiber.Mixture.Form.back_emb
#print axioms EntropyFiber.Mixture.Form.max_two_pow
#print axioms EntropyFiber.Mixture.Form.validN_iff
#print axioms EntropyFiber.Mixture.Form.gateN_iff
#print axioms EntropyFiber.Mixture.Form.sn_valid
#print axioms EntropyFiber.Mixture.Form.fw_eq
#print axioms EntropyFiber.Mixture.Form.sum_back
#print axioms EntropyFiber.Mixture.Form.total_fwF
#print axioms EntropyFiber.Mixture.Form.formed_law
#print axioms EntropyFiber.Mixture.Form.formed_act
#print axioms EntropyFiber.Mixture.Form.formed_time
#print axioms EntropyFiber.Mixture.Form.get_inputs_cases
#print axioms EntropyFiber.Mixture.Form.len_nat_le
#print axioms EntropyFiber.Mixture.Form.len_inputs
#print axioms EntropyFiber.Mixture.Form.form_setup
#print axioms EntropyFiber.Mixture.Link.toPt_apply
#print axioms EntropyFiber.Mixture.Link.rep_lt
#print axioms EntropyFiber.Mixture.Link.height_eq
#print axioms EntropyFiber.Mixture.Link.headNum_le
#print axioms EntropyFiber.Mixture.Link.rect_rep
#print axioms EntropyFiber.Mixture.Link.refined_eq
#print axioms EntropyFiber.Mixture.Link.env_ne_top
#print axioms EntropyFiber.Mixture.Link.V_setup
#print axioms EntropyFiber.Mixture.Link.mass_eq
#print axioms EntropyFiber.Mixture.Link.cw_pos
#print axioms EntropyFiber.Mixture.Link.pointLaw_refined
#print axioms EntropyFiber.Mixture.Link.ofDyadic_b₀
#print axioms EntropyFiber.Mixture.Link.mixture
#print axioms EntropyFiber.Mixture.Link.proposal_work
#print axioms EntropyFiber.Mixture.Link.mixture_act
#print axioms EntropyFiber.Mixture.Link.mixture_machine
#print axioms EntropyFiber.Mixture.Link.corner_K
#print axioms EntropyFiber.Mixture.Link.prepSteps_le
#print axioms EntropyFiber.Mixture.Link.split_rep
#print axioms EntropyFiber.Mixture.Link.open_iff
#print axioms EntropyFiber.Mixture.Link.copiesAt_le
#print axioms EntropyFiber.Mixture.Link.hi_bounds
#print axioms EntropyFiber.Mixture.Link.headNum_closed
#print axioms EntropyFiber.Mixture.Link.headNum_open
#print axioms EntropyFiber.Mixture.Link.gated_headNum
#print axioms EntropyFiber.Mixture.Link.roundArg_width
#print axioms EntropyFiber.Mixture.Link.round_runs
#print axioms EntropyFiber.Mixture.Link.rd_eq
#print axioms EntropyFiber.Mixture.Link.hi_num
#print axioms EntropyFiber.Mixture.Link.rd_headNum
#print axioms EntropyFiber.Mixture.family
#print axioms EntropyFiber.Mixture.family_round
#print axioms EntropyFiber.Mixture.volume_bits
#print axioms EntropyFiber.Mixture.width_bits
#print axioms EntropyFiber.Mixture.table_transport
#print axioms EntropyFiber.Mixture.dim_eq_of_I
#print axioms EntropyFiber.Mixture.family_tables
#print axioms EntropyFiber.Mixture.family_width_bits
#print axioms EntropyFiber.Mixture.family_volume_bits
#print axioms EntropyFiber.Mixture.budget_sup
#print axioms EntropyFiber.Mixture.family_prep
#print axioms EntropyFiber.Mixture.family_prep_program
#print axioms EntropyFiber.Mixture.Prep.reloc_lt
#print axioms EntropyFiber.Mixture.Prep.reloc_ge
#print axioms EntropyFiber.Mixture.Prep.reloc_injective
#print axioms EntropyFiber.Mixture.Prep.graft_self
#print axioms EntropyFiber.Mixture.Prep.getD_eq
#print axioms EntropyFiber.Mixture.Prep.frame_pair
#print axioms EntropyFiber.Mixture.Prep.runs_reloc
#print axioms EntropyFiber.Mixture.Prep.call_step
#print axioms EntropyFiber.Mixture.Prep.length_results
#print axioms EntropyFiber.Mixture.Prep.results_succ
#print axioms EntropyFiber.Mixture.Prep.chain_runs
#print axioms EntropyFiber.Mixture.Prep.ops_add
#print axioms EntropyFiber.Mixture.Prep.opsAll_add
#print axioms EntropyFiber.Mixture.Prep.opsAll_length
#print axioms EntropyFiber.Mixture.Prep.opsAll_lt
#print axioms EntropyFiber.Mixture.Prep.frame_output
#print axioms EntropyFiber.Mixture.Prep.program_spec'
#print axioms EntropyFiber.Mixture.Prep.pre_add
#print axioms EntropyFiber.Mixture.Prep.nE_vars
#print axioms EntropyFiber.Mixture.Prep.blockE_vars
#print axioms EntropyFiber.Mixture.Prep.pre_vars
#print axioms EntropyFiber.Mixture.Prep.outputs_pre
#print axioms EntropyFiber.Mixture.Prep.reg_mem
#print axioms EntropyFiber.Mixture.Prep.reg_bounds
#print axioms EntropyFiber.Mixture.Prep.reg_injective
#print axioms EntropyFiber.Mixture.Prep.get_reg
#print axioms EntropyFiber.Mixture.Prep.len_two_pow
#print axioms EntropyFiber.Mixture.Prep.nE_val
#print axioms EntropyFiber.Mixture.Prep.coordE_val
#print axioms EntropyFiber.Mixture.Prep.store_mode
#print axioms EntropyFiber.Mixture.Prep.store_block
#print axioms EntropyFiber.Mixture.Prep.near_eq
#print axioms EntropyFiber.Mixture.Prep.cu_emb
#print axioms EntropyFiber.Mixture.Prep.kf_zero
#print axioms EntropyFiber.Mixture.Prep.cconst_emb
#print axioms EntropyFiber.Mixture.Prep.cconst_le
#print axioms EntropyFiber.Mixture.Prep.nIn_eq
#print axioms EntropyFiber.Mixture.Prep.valMap_mode
#print axioms EntropyFiber.Mixture.Prep.valMap_block
#print axioms EntropyFiber.Mixture.Prep.valMap_lt
#print axioms EntropyFiber.Mixture.Prep.valMap_inj
#print axioms EntropyFiber.Mixture.Prep.formSrc_width
#print axioms EntropyFiber.Mixture.Prep.formSrc_num
#print axioms EntropyFiber.Mixture.Prep.formSrc_c
#print axioms EntropyFiber.Mixture.Prep.formSrc_lt
#print axioms EntropyFiber.Mixture.Prep.uAt_inj
#print axioms EntropyFiber.Mixture.Prep.get_inputs_width
#print axioms EntropyFiber.Mixture.Prep.get_inputs_num
#print axioms EntropyFiber.Mixture.Prep.get_inputs_c
#print axioms EntropyFiber.Mixture.Prep.formSrc_inj
#print axioms EntropyFiber.Mixture.Prep.results_prefix
#print axioms EntropyFiber.Mixture.Prep.get_results
#print axioms EntropyFiber.Mixture.Prep.frame_results
#print axioms EntropyFiber.Mixture.Prep.hi_range
#print axioms EntropyFiber.Mixture.Prep.cu_K
#print axioms EntropyFiber.Mixture.Prep.fw_congr
#print axioms EntropyFiber.Mixture.Prep.emb_toH
#print axioms EntropyFiber.Mixture.Prep.prep_face
#print axioms EntropyFiber.Mixture.Prep.pre_transport
#print axioms EntropyFiber.Mixture.Prep.prepCmd_transport
#print axioms EntropyFiber.Mixture.Prep.prepCmd_support
#print axioms EntropyFiber.Mixture.Prep.family_pre
#print axioms EntropyFiber.Mixture.Prep.family_prep_machine
#print axioms EntropyFiber.Mixture.family_machine
#print axioms EntropyFiber.Test.Mixture.card_ex
#print axioms EntropyFiber.Test.Mixture.card_ex_bound
#print axioms EntropyFiber.Test.Mixture.S_ex
#print axioms EntropyFiber.Test.Mixture.wt_tail
#print axioms EntropyFiber.Test.Mixture.wt_head
#print axioms EntropyFiber.Test.Mixture.sum_wt
#print axioms EntropyFiber.Test.Mixture.cw_pos_ex
#print axioms EntropyFiber.Test.Mixture.total_ex
#print axioms EntropyFiber.Test.Mixture.tsum_env_ex
#print axioms EntropyFiber.Test.Mixture.pointLaw_ex
#print axioms EntropyFiber.Test.Mixture.sum_wt_empty
#print axioms EntropyFiber.Test.Mixture.pointLaw_empty_head
#print axioms EntropyFiber.Test.Mixture.rd_values
#print axioms EntropyFiber.Test.Mixture.fw_tail
#print axioms EntropyFiber.Test.Mixture.sum_fw
#print axioms EntropyFiber.Test.Mixture.fw_missing
#print axioms EntropyFiber.Test.Mixture.fw_open
#print axioms EntropyFiber.Test.Mixture.ratio_four
#print axioms EntropyFiber.Test.Mixture.truncW_three
#print axioms EntropyFiber.Test.Mixture.truncLaw_zero
#print axioms EntropyFiber.Test.Mixture.truncLaw_out
#print axioms EntropyFiber.Test.Mixture.shiftLaw_below
#print axioms EntropyFiber.Test.Mixture.reloc_values
#print axioms EntropyFiber.Test.Mixture.callMap_values
#print axioms EntropyFiber.Test.Mixture.results_values
#print axioms EntropyFiber.Test.Mixture.get_results_value
#print axioms EntropyFiber.Test.Mixture.vMax_value
#print axioms EntropyFiber.Test.Mixture.axisAct_branches

end EntropyFiber.Test.Mixture
