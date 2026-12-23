module

public import EntropyFiber.Contracts
public import PaperLib.Optimization.IntegerProgramming.GraverBasis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace EntropyFiber.Graver

open Matrix

section Helpers

variable {m : ℕ}

/-- Coordinatewise characterization of `ConformalLe` on integer vectors (as in FiberMix). -/
theorem conformalLe_iff_box {v w : Move m} :
    ConformalLe v w ↔
      ∀ i, (0 ≤ w i → 0 ≤ v i ∧ v i ≤ w i) ∧ (w i ≤ 0 → w i ≤ v i ∧ v i ≤ 0) := by
  constructor
  · intro h i
    have hlo := h.min_zero_le i
    have hhi := h.le_max_zero i
    constructor
    · intro hw
      rw [min_eq_left hw] at hlo
      rw [max_eq_right hw] at hhi
      exact ⟨hlo, hhi⟩
    · intro hw
      rw [min_eq_right hw] at hlo
      rw [max_eq_left hw] at hhi
      exact ⟨hlo, hhi⟩
  · intro h i
    rcases le_total 0 (w i) with hw | hw
    · obtain ⟨hv0, hvw⟩ := (h i).1 hw
      rw [abs_of_nonneg hv0, abs_of_nonneg hw]
      exact ⟨mul_nonneg hv0 hw, hvw⟩
    · obtain ⟨hwv, hv0⟩ := (h i).2 hw
      rw [abs_of_nonpos hv0, abs_of_nonpos hw]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hv0 hw, by omega⟩

/-- Adding a vector conformal to `y - x` stays coordinatewise between `x` and `y`. -/
theorem add_between_of_conformal {x y p : Move m} (hp : ConformalLe p (y - x)) (i : Fin m) :
    min (x i) (y i) ≤ x i + p i ∧ x i + p i ≤ max (x i) (y i) := by
  have hb := conformalLe_iff_box.mp hp i
  simp only [Pi.sub_apply] at hb
  rcases le_total (x i) (y i) with hxy | hxy
  · have h := hb.1 (by omega)
    rw [min_eq_left hxy, max_eq_right hxy]
    omega
  · have h := hb.2 (by omega)
    rw [min_eq_right hxy, max_eq_left hxy]
    omega

/-- Adding a move conformal to `y - x` keeps a nonnegative point nonnegative. -/
theorem add_nonneg_of_conformal {x y : Point m} {p : Move m}
    (hp : ConformalLe p (fun i => (y i : ℤ) - (x i : ℤ))) (i : Fin m) :
    0 ≤ (x i : ℤ) + p i := by
  have h := add_between_of_conformal (x := fun j => (x j : ℤ)) (y := fun j => (y j : ℤ)) hp i
  have hx : (0 : ℤ) ≤ (x i : ℤ) := Int.natCast_nonneg _
  have hy : (0 : ℤ) ≤ (y i : ℤ) := Int.natCast_nonneg _
  exact le_trans (le_min hx hy) h.1

/-- Partial sums of a conformal decomposition are conformal to the total displacement. -/
theorem partialSum_conformal {ι : Type*} {s : Finset ι} {g : ι → Move m} {c μ : ι → ℕ}
    {d : Move m} (hd : d = ∑ k ∈ s, (c k : ℤ) • g k)
    (hconf : ∀ k ∈ s, ConformalLe (g k) d) (hμ : ∀ k ∈ s, μ k ≤ c k) :
    ConformalLe (∑ k ∈ s, (μ k : ℤ) • g k) d :=
  conformalLe_sum_of_conformalLe hd hconf hμ

end Helpers

/-! ## Graver basis of a model and of a face -/

section Basis

variable {s m : ℕ}

/-- The finite Graver basis of the integer matrix `M.A`. -/
noncomputable def graver (M : Model s m) : Finset (Move m) :=
  (M.A.graverBasis_finite).toFinset

@[simp]
theorem mem_graver {M : Model s m} {g : Move m} :
    g ∈ graver M ↔
      M.A.mulVec g = 0 ∧ g ≠ 0 ∧
        ∀ h : Move m, M.A.mulVec h = 0 → h ≠ 0 → ConformalLe h g → h = g := by
  simp [graver, Matrix.mem_graverBasis_iff, LinearMap.mem_ker]

theorem graver_kernel {M : Model s m} {g : Move m} (hg : g ∈ graver M) :
    M.A.mulVec g = 0 :=
  (mem_graver.mp hg).1

theorem graver_ne_zero {M : Model s m} {g : Move m} (hg : g ∈ graver M) :
    g ≠ 0 :=
  (mem_graver.mp hg).2.1

theorem neg_mem_graver {M : Model s m} {g : Move m} (hg : g ∈ graver M) :
    -g ∈ graver M := by
  have hg' : g ∈ M.A.graverBasis := (Set.Finite.mem_toFinset _).mp hg
  exact (Set.Finite.mem_toFinset _).mpr ((Matrix.neg_mem_graverBasis_iff).mpr hg')

theorem graver_eq_empty_of_trivial {M : Model s m} (h : ∀ g : Move m, M.A.mulVec g = 0 → g = 0) :
    graver M = ∅ :=
  Finset.eq_empty_of_forall_notMem fun g hg => graver_ne_zero hg (h g (graver_kernel hg))

/-- Conformal Graver decomposition of any integer kernel vector of `M.A`. -/
theorem decompose (M : Model s m) {d : Move m} (hd : M.A.mulVec d = 0) :
    ∃ (r : ℕ) (g : Fin r → Move m) (c : Fin r → ℕ),
      (∀ l, 0 < c l) ∧ (∀ l, g l ∈ graver M) ∧ (∀ l, ConformalLe (g l) d) ∧
      Function.Injective g ∧ d = ∑ l, (c l : ℤ) • g l := by
  have hd' : d ∈ LinearMap.ker M.A.mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hd
  obtain ⟨r, g, c, hc, hg, hconf, hinj, hsum⟩ := M.A.exists_conformal_graver_sum hd'
  exact ⟨r, g, c, hc, fun l => (Set.Finite.mem_toFinset _).mpr (hg l), hconf, hinj, hsum⟩

/-- The finite Graver basis of the restricted kernel `F.kernel` on a face `F`. -/
noncomputable def faceGraver {M : Model s m} {b : RHS s} (F : Face M b) : Finset (Move m) := by
  classical
  exact (graver M).filter (fun g => ∀ i, i ∉ F.I → g i = 0)

theorem faceGraver_subset_graver {M : Model s m} {b : RHS s} (F : Face M b) :
    faceGraver F ⊆ graver M := by
  classical
  exact Finset.filter_subset _ _

theorem mem_faceGraver {M : Model s m} {b : RHS s} {F : Face M b} {g : Move m} :
    g ∈ faceGraver F ↔
      F.kernel g ∧ g ≠ 0 ∧
        ∀ h : Move m, F.kernel h → h ≠ 0 → ConformalLe h g → h = g := by
  classical
  simp only [faceGraver, Finset.mem_filter, mem_graver, Face.kernel]
  constructor
  · rintro ⟨⟨hker, hne, hmin⟩, hzero⟩
    exact ⟨⟨hker, hzero⟩, hne, fun h hh h0 hconf => hmin h hh.1 h0 hconf⟩
  · rintro ⟨⟨hker, hzero⟩, hne, hmin⟩
    refine ⟨⟨hker, hne, fun h hh h0 hconf => ?_⟩, hzero⟩
    have hhzero : ∀ i, i ∉ F.I → h i = 0 := fun i hi => by
      have habs := hconf.abs_le i
      rw [hzero i hi, abs_zero] at habs
      exact abs_nonpos_iff.mp habs
    exact hmin h ⟨hh, hhzero⟩ h0 hconf

theorem neg_mem_faceGraver {M : Model s m} {b : RHS s} {F : Face M b} {g : Move m}
    (hg : g ∈ faceGraver F) : -g ∈ faceGraver F := by
  classical
  simp only [faceGraver, Finset.mem_filter] at hg ⊢
  exact ⟨neg_mem_graver hg.1, fun i hi => by simp [hg.2 i hi]⟩

/-- Conformal Graver decomposition inside a face's integer kernel `F.kernel`. -/
theorem decompose_face {M : Model s m} {b : RHS s} (F : Face M b) {d : Move m}
    (hd : F.kernel d) :
    ∃ (r : ℕ) (g : Fin r → Move m) (c : Fin r → ℕ),
      (∀ l, 0 < c l) ∧ (∀ l, g l ∈ faceGraver F) ∧ (∀ l, ConformalLe (g l) d) ∧
      Function.Injective g ∧ d = ∑ l, (c l : ℤ) • g l := by
  classical
  obtain ⟨r, g, c, hc, hg, hconf, hinj, hsum⟩ := decompose M hd.1
  refine ⟨r, g, c, hc, fun l => ?_, hconf, hinj, hsum⟩
  simp only [faceGraver, Finset.mem_filter]
  refine ⟨hg l, fun i hi => ?_⟩
  have habs := (hconf l).abs_le i
  rw [hd.2 i hi, abs_zero] at habs
  exact abs_nonpos_iff.mp habs

end Basis

/-! ## Feasible steps -/

section Steps

variable {s m : ℕ}

/-- A move `g` is feasible from `x` if `x + g ≥ 0` coordinatewise. -/
def stepFeasible (x : Point m) (g : Move m) : Prop :=
  ∀ i, 0 ≤ (x i : ℤ) + g i

instance (x : Point m) (g : Move m) : Decidable (stepFeasible x g) :=
  Fintype.decidableForallFintype

/-- The nonnegative integer point obtained by applying `g` to `x`. -/
def applyMove (x : Point m) (g : Move m) : Point m :=
  fun i => ((x i : ℤ) + g i).toNat

theorem applyMove_cast {x : Point m} {g : Move m} (hf : stepFeasible x g) (i : Fin m) :
    (applyMove x g i : ℤ) = (x i : ℤ) + g i :=
  Int.toNat_of_nonneg (hf i)

theorem stepFeasible_of_conformal {x y : Point m} {g : Move m}
    (hg : ConformalLe g (fun i => (y i : ℤ) - (x i : ℤ))) :
    stepFeasible x g :=
  add_nonneg_of_conformal hg

theorem applyMove_mem_fiber {M : Model s m} {b : RHS s} {x : Point m} {g : Move m}
    (hx : x ∈ M.fiber b) (hg : M.A.mulVec g = 0) (hf : stepFeasible x g) :
    applyMove x g ∈ M.fiber b := by
  rw [Model.mem_fiber] at hx ⊢
  rw [Model.feasible] at hx ⊢
  have hcast : (fun i => (applyMove x g i : ℤ)) = (fun i => (x i : ℤ)) + g := by
    funext i
    exact applyMove_cast hf i
  rw [hcast, Matrix.mulVec_add, hx, hg, add_zero]

theorem coord_eq_zero_of_not_mem_face {M : Model s m} {b : RHS s} (F : Face M b)
    {x : Point m} (hx : x ∈ M.fiber b) {i : Fin m} (hi : i ∉ F.I) :
    x i = 0 := by
  by_contra hne
  have hpos : 0 < (x i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hreal : M.realFeasible b (fun j => (x j : ℝ)) := by
    refine ⟨fun j => Nat.cast_nonneg _, ?_⟩
    funext r
    have h := congrFun ((M.mem_fiber b).mp hx) r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h ⊢
    exact_mod_cast h
  exact hi ((F.active i).mpr ⟨fun j => (x j : ℝ), hreal, hpos⟩)

theorem mem_faceGraver_of_stepFeasible {M : Model s m} {b : RHS s} (F : Face M b)
    {x : Point m} {g : Move m} (hx : x ∈ M.fiber b) (hg : g ∈ graver M)
    (hf : stepFeasible x g) : g ∈ faceGraver F := by
  classical
  simp only [faceGraver, Finset.mem_filter]
  refine ⟨hg, fun i hi => ?_⟩
  have hx0 : x i = 0 := coord_eq_zero_of_not_mem_face F hx hi
  have hy : applyMove x g ∈ M.fiber b := applyMove_mem_fiber hx (graver_kernel hg) hf
  have hy0 : applyMove x g i = 0 := coord_eq_zero_of_not_mem_face F hy hi
  have hcast := applyMove_cast hf i
  rw [hx0, hy0] at hcast
  omega

end Steps

/-! ## Single-coordinate factorial ratio monotonicity -/

section CellRatio

noncomputable section

/-- Single-coordinate Poisson mass `w^n / n!`. -/
def cellMass (w : ℝ) (n : ℕ) : ℝ :=
  w ^ n / (n.factorial : ℝ)

theorem cellMass_pos {w : ℝ} (hw : 0 < w) (n : ℕ) : 0 < cellMass w n := by
  unfold cellMass
  positivity

theorem factorial_add_eq (n k : ℕ) :
    ((n + k).factorial : ℝ) =
      (n.factorial : ℝ) * ∏ j ∈ Finset.range k, ((n + j + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    ring

theorem factorial_sub_eq {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℝ) =
      ((n - k).factorial : ℝ) * ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [ih hk', Finset.prod_range_succ, hsub, Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((n - (k + 1) + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) := by
      congr 1; omega
    rw [hcast]
    ring

/-- Explicit ratio for an upward step `n ↦ n + k`. -/
theorem cellRatio_up_eq {w : ℝ} (hw : 0 < w) (n k : ℕ) :
    cellMass w (n + k) / cellMass w n =
      w ^ k / ∏ j ∈ Finset.range k, ((n + j + 1 : ℕ) : ℝ) := by
  unfold cellMass
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hprod : (∏ j ∈ Finset.range k, ((n + j + 1 : ℕ) : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    positivity
  rw [factorial_add_eq, pow_add]
  field_simp

/-- Explicit ratio for a downward step `n ↦ n - k` (when `k ≤ n`). -/
theorem cellRatio_down_eq {w : ℝ} (hw : 0 < w) {n k : ℕ} (hk : k ≤ n) :
    cellMass w (n - k) / cellMass w n =
      (∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) / w ^ k := by
  unfold cellMass
  have hfac : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hw0 : w ≠ 0 := hw.ne'
  have hpow : w ^ n = w ^ (n - k) * w ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [factorial_sub_eq hk, hpow]
  field_simp

/-- Upward step ratios decrease as the starting point increases. -/
theorem cellRatio_up_antitone {w : ℝ} (hw : 0 < w) {n n' : ℕ} (h : n ≤ n') (k : ℕ) :
    cellMass w (n' + k) / cellMass w n' ≤ cellMass w (n + k) / cellMass w n := by
  rw [cellRatio_up_eq hw n' k, cellRatio_up_eq hw n k]
  have hpos : 0 < ∏ j ∈ Finset.range k, ((n + j + 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun j _ => by positivity
  have hle : ∏ j ∈ Finset.range k, ((n + j + 1 : ℕ) : ℝ) ≤
      ∏ j ∈ Finset.range k, ((n' + j + 1 : ℕ) : ℝ) := by
    gcongr
  exact div_le_div_of_nonneg_left (by positivity) hpos hle

/-- Downward step ratios increase as the starting point increases. -/
theorem cellRatio_down_monotone {w : ℝ} (hw : 0 < w) {n n' k : ℕ} (hk : k ≤ n) (h : n ≤ n') :
    cellMass w (n - k) / cellMass w n ≤ cellMass w (n' - k) / cellMass w n' := by
  rw [cellRatio_down_eq hw hk, cellRatio_down_eq hw (le_trans hk h)]
  have hle : ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) ≤
      ∏ j ∈ Finset.range k, ((n' - j : ℕ) : ℝ) := by
    gcongr
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- Repeated upward steps of size `k` are bounded by the `c`-th power of one step from `x`. -/
theorem cellRatio_up_mul_le {w : ℝ} (hw : 0 < w) (x k c : ℕ) :
    cellMass w (x + c * k) / cellMass w x ≤ (cellMass w (x + k) / cellMass w x) ^ c := by
  induction c with
  | zero =>
    simp [div_self (cellMass_pos hw x).ne']
  | succ c ih =>
    have hmul : x + (c + 1) * k = (x + c * k) + k := by ring
    rw [hmul, pow_succ]
    have hsplit : cellMass w (x + c * k + k) / cellMass w x =
        (cellMass w (x + c * k) / cellMass w x) *
          (cellMass w (x + c * k + k) / cellMass w (x + c * k)) := by
      have hpos := (cellMass_pos hw (x + c * k)).ne'
      field_simp
    rw [hsplit]
    have hstep : cellMass w (x + c * k + k) / cellMass w (x + c * k) ≤
        cellMass w (x + k) / cellMass w x :=
      cellRatio_up_antitone hw (Nat.le_add_right x (c * k)) k
    exact mul_le_mul ih hstep
      (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le)
      (pow_nonneg (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le) c)

/-- Repeated downward steps of size `k` are bounded by the `c`-th power of one step from `x`. -/
theorem cellRatio_down_mul_le {w : ℝ} (hw : 0 < w) {x k c : ℕ} (hck : c * k ≤ x) :
    cellMass w (x - c * k) / cellMass w x ≤ (cellMass w (x - k) / cellMass w x) ^ c := by
  induction c with
  | zero =>
    simp [div_self (cellMass_pos hw x).ne']
  | succ c ih =>
    have hck' : c * k ≤ x := le_trans (Nat.mul_le_mul_right k (Nat.le_succ c)) hck
    have hsub : x - (c + 1) * k = (x - c * k) - k := by
      rw [Nat.add_mul, one_mul, Nat.sub_sub]
    have hkx : k ≤ x - c * k := by
      have : c * k + k ≤ x := by simpa [Nat.add_mul, one_mul] using hck
      omega
    rw [hsub, pow_succ]
    have hsplit : cellMass w (x - c * k - k) / cellMass w x =
        (cellMass w (x - c * k) / cellMass w x) *
          (cellMass w (x - c * k - k) / cellMass w (x - c * k)) := by
      have hpos := (cellMass_pos hw (x - c * k)).ne'
      field_simp
    rw [hsplit]
    have hstep : cellMass w (x - c * k - k) / cellMass w (x - c * k) ≤
        cellMass w (x - k) / cellMass w x :=
      cellRatio_down_monotone hw hkx (Nat.sub_le x (c * k))
    exact mul_le_mul (ih hck') hstep
      (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le)
      (pow_nonneg (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le) c)

/-- Sum of upward steps in one coordinate. -/
theorem cellRatio_up_sum_le {ι : Type*} {w : ℝ} (hw : 0 < w) (s : Finset ι)
    (x : ℕ) (k c : ι → ℕ) :
    cellMass w (x + ∑ l ∈ s, c l * k l) / cellMass w x ≤
      ∏ l ∈ s, (cellMass w (x + k l) / cellMass w x) ^ c l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [div_self (cellMass_pos hw x).ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← add_assoc]
    have hsplit : cellMass w (x + c a * k a + ∑ l ∈ s, c l * k l) / cellMass w x =
        (cellMass w (x + ∑ l ∈ s, c l * k l) / cellMass w x) *
          (cellMass w (x + ∑ l ∈ s, c l * k l + c a * k a) /
            cellMass w (x + ∑ l ∈ s, c l * k l)) := by
      have hpos := (cellMass_pos hw (x + ∑ l ∈ s, c l * k l)).ne'
      have heq : x + c a * k a + ∑ l ∈ s, c l * k l =
          x + ∑ l ∈ s, c l * k l + c a * k a := by omega
      rw [heq]
      field_simp
    rw [hsplit, mul_comm]
    have hstep1 : cellMass w (x + ∑ l ∈ s, c l * k l + c a * k a) /
        cellMass w (x + ∑ l ∈ s, c l * k l) ≤
        (cellMass w (x + ∑ l ∈ s, c l * k l + k a) /
          cellMass w (x + ∑ l ∈ s, c l * k l)) ^ c a :=
      cellRatio_up_mul_le hw (x + ∑ l ∈ s, c l * k l) (k a) (c a)
    have hstep2 : (cellMass w (x + ∑ l ∈ s, c l * k l + k a) /
        cellMass w (x + ∑ l ∈ s, c l * k l)) ^ c a ≤
        (cellMass w (x + k a) / cellMass w x) ^ c a :=
      pow_le_pow_left₀
        (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le)
        (cellRatio_up_antitone hw (Nat.le_add_right x _) (k a)) (c a)
    exact mul_le_mul (le_trans hstep1 hstep2) ih
      (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le)
      (pow_nonneg (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le) _)

/-- Sum of downward steps in one coordinate. -/
theorem cellRatio_down_sum_le {ι : Type*} {w : ℝ} (hw : 0 < w) (s : Finset ι)
    {x : ℕ} (k c : ι → ℕ) (hsum : ∑ l ∈ s, c l * k l ≤ x) :
    cellMass w (x - ∑ l ∈ s, c l * k l) / cellMass w x ≤
      ∏ l ∈ s, (cellMass w (x - k l) / cellMass w x) ^ c l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [div_self (cellMass_pos hw x).ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    rw [Finset.prod_insert ha]
    have hs_le : ∑ l ∈ s, c l * k l ≤ x := le_trans (Nat.le_add_left _ _) hsum
    have ha_le : c a * k a ≤ x - ∑ l ∈ s, c l * k l := by omega
    have hsub : x - (c a * k a + ∑ l ∈ s, c l * k l) =
        (x - ∑ l ∈ s, c l * k l) - c a * k a := by
      rw [add_comm, Nat.sub_sub]
    rw [hsub]
    have hsplit : cellMass w (x - ∑ l ∈ s, c l * k l - c a * k a) / cellMass w x =
        (cellMass w (x - ∑ l ∈ s, c l * k l - c a * k a) /
          cellMass w (x - ∑ l ∈ s, c l * k l)) *
          (cellMass w (x - ∑ l ∈ s, c l * k l) / cellMass w x) := by
      have hpos := (cellMass_pos hw (x - ∑ l ∈ s, c l * k l)).ne'
      field_simp
    rw [hsplit]
    have hstep1 : cellMass w (x - ∑ l ∈ s, c l * k l - c a * k a) /
        cellMass w (x - ∑ l ∈ s, c l * k l) ≤
        (cellMass w (x - ∑ l ∈ s, c l * k l - k a) /
          cellMass w (x - ∑ l ∈ s, c l * k l)) ^ c a :=
      cellRatio_down_mul_le hw ha_le
    have hstep2 : (cellMass w (x - ∑ l ∈ s, c l * k l - k a) /
        cellMass w (x - ∑ l ∈ s, c l * k l)) ^ c a ≤
        (cellMass w (x - k a) / cellMass w x) ^ c a := by
      by_cases hca : c a = 0
      · simp [hca]
      · have hka_le : k a ≤ x - ∑ l ∈ s, c l * k l := by
          have h1 : 1 * k a ≤ c a * k a := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hca)
          omega
        exact pow_le_pow_left₀
          (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le)
          (cellRatio_down_monotone hw hka_le (Nat.sub_le x _)) (c a)
    exact mul_le_mul (le_trans hstep1 hstep2) (ih hs_le)
      (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le)
      (pow_nonneg (div_nonneg (cellMass_pos hw _).le (cellMass_pos hw _).le) _)

/-- Single-coordinate ratio bound for any conformal integer decomposition. -/
theorem cellRatio_conformal_le {ι : Type*} {w : ℝ} (hw : 0 < w) (s : Finset ι)
    {x y : ℕ} {g : ι → ℤ} {c : ι → ℕ}
    (hd : (y : ℤ) - (x : ℤ) = ∑ l ∈ s, (c l : ℤ) * g l)
    (hconf : ∀ l ∈ s, 0 ≤ g l * ((y : ℤ) - (x : ℤ)) ∧ |g l| ≤ |(y : ℤ) - (x : ℤ)|) :
    cellMass w y / cellMass w x ≤
      ∏ l ∈ s, (cellMass w ((x : ℤ) + g l).toNat / cellMass w x) ^ c l := by
  rcases le_total x y with hxy | hxy
  · have hnn : ∀ l ∈ s, 0 ≤ g l := fun l hl => by
      have ⟨hmul, habs⟩ := hconf l hl
      by_cases hEq : x = y
      · subst hEq
        simp at habs
        omega
      · have hpos : (0 : ℤ) < (y : ℤ) - (x : ℤ) := by omega
        exact nonneg_of_mul_nonneg_left hmul hpos
    let k : ι → ℕ := fun l => (g l).toNat
    have hy : y = x + ∑ l ∈ s, c l * k l := by
      have hcast : ((x + ∑ l ∈ s, c l * k l : ℕ) : ℤ) = (y : ℤ) := by
        push_cast
        have hsum : ∑ l ∈ s, (c l : ℤ) * (k l : ℤ) = ∑ l ∈ s, (c l : ℤ) * g l := by
          refine Finset.sum_congr rfl fun l hl => ?_
          simp only [k, Int.toNat_of_nonneg (hnn l hl)]
        linarith
      exact_mod_cast hcast.symm
    have hprod : ∏ l ∈ s, (cellMass w (x + k l) / cellMass w x) ^ c l =
        ∏ l ∈ s, (cellMass w ((x : ℤ) + g l).toNat / cellMass w x) ^ c l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hstep : ((x : ℤ) + g l).toNat = x + k l := by
        have := hnn l hl
        simp only [k]
        omega
      rw [hstep]
    rw [hy, ← hprod]
    exact cellRatio_up_sum_le hw s x k c
  · have hnp : ∀ l ∈ s, g l ≤ 0 := fun l hl => by
      have ⟨hmul, habs⟩ := hconf l hl
      by_cases hEq : x = y
      · subst hEq
        simp at habs
        omega
      · have hneg : (y : ℤ) - (x : ℤ) < 0 := by omega
        exact nonpos_of_mul_nonneg_left hmul hneg
    let k : ι → ℕ := fun l => (-g l).toNat
    have hsum_le : ∑ l ∈ s, c l * k l ≤ x := by
      have hcast : ((∑ l ∈ s, c l * k l : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) := by
        push_cast
        have hsum : ∑ l ∈ s, (c l : ℤ) * (k l : ℤ) = -∑ l ∈ s, (c l : ℤ) * g l := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          have := hnp l hl
          simp only [k]
          have : ((-g l).toNat : ℤ) = -g l := Int.toNat_of_nonneg (by omega)
          rw [this]
          ring
        linarith
      omega
    have hy : y = x - ∑ l ∈ s, c l * k l := by
      have hcast : ((∑ l ∈ s, c l * k l : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) := by
        push_cast
        have hsum : ∑ l ∈ s, (c l : ℤ) * (k l : ℤ) = -∑ l ∈ s, (c l : ℤ) * g l := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          have := hnp l hl
          simp only [k]
          have : ((-g l).toNat : ℤ) = -g l := Int.toNat_of_nonneg (by omega)
          rw [this]
          ring
        linarith
      omega
    have hprod : ∏ l ∈ s, (cellMass w (x - k l) / cellMass w x) ^ c l =
        ∏ l ∈ s, (cellMass w ((x : ℤ) + g l).toNat / cellMass w x) ^ c l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hstep : ((x : ℤ) + g l).toNat = x - k l := by
        have := hnp l hl
        simp only [k]
        omega
      rw [hstep]
    rw [hy, ← hprod]
    exact cellRatio_down_sum_le hw s k c hsum_le

end
end CellRatio

/-! ## Global ratio bound and local mode certification (Lemma 9.5) -/

section ModeCertification

noncomputable section

variable {s m : ℕ}

theorem q_eq_prod_cellMass (w : Weights m) (x : Point m) :
    q w x = ∏ i, cellMass (w.val i) (x i) :=
  rfl

/-- Global mass ratio bound from any conformal decomposition of `y - x`. -/
theorem q_ratio_le_prod_pow (w : Weights m) {x y : Point m} {r : ℕ}
    {g : Fin r → Move m} {c : Fin r → ℕ}
    (hd : (fun i => (y i : ℤ) - (x i : ℤ)) = ∑ l, (c l : ℤ) • g l)
    (hconf : ∀ l, ConformalLe (g l) (fun i => (y i : ℤ) - (x i : ℤ))) :
    q w y / q w x ≤ ∏ l, (q w (applyMove x (g l)) / q w x) ^ c l := by
  have hq : q w y / q w x = ∏ i, (cellMass (w.val i) (y i) / cellMass (w.val i) (x i)) := by
    simp only [q_eq_prod_cellMass, Finset.prod_div_distrib]
  have hrhs : ∏ l, (q w (applyMove x (g l)) / q w x) ^ c l =
      ∏ i, ∏ l, (cellMass (w.val i) (applyMove x (g l) i) / cellMass (w.val i) (x i)) ^ c l := by
    calc ∏ l, (q w (applyMove x (g l)) / q w x) ^ c l
        = ∏ l, ∏ i, (cellMass (w.val i) (applyMove x (g l) i) / cellMass (w.val i) (x i)) ^ c l := by
            refine Finset.prod_congr rfl fun l _ => ?_
            simp only [q_eq_prod_cellMass]
            rw [← Finset.prod_div_distrib, Finset.prod_pow]
      _ = ∏ i, ∏ l, (cellMass (w.val i) (applyMove x (g l) i) / cellMass (w.val i) (x i)) ^ c l :=
            Finset.prod_comm
  rw [hq, hrhs]
  have hnn : ∀ i : Fin m, 0 ≤ cellMass (w.val i) (y i) / cellMass (w.val i) (x i) := fun i =>
    div_nonneg (cellMass_pos (w.property i) _).le (cellMass_pos (w.property i) _).le
  have hle : ∀ i : Fin m,
      cellMass (w.val i) (y i) / cellMass (w.val i) (x i) ≤
        ∏ l, (cellMass (w.val i) (applyMove x (g l) i) / cellMass (w.val i) (x i)) ^ c l := by
    intro i
    have hdi : (y i : ℤ) - (x i : ℤ) = ∑ l ∈ Finset.univ, (c l : ℤ) * g l i := by
      have := congrFun hd i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact cellRatio_conformal_le (w.property i) Finset.univ hdi (fun l _ => hconf l i)
  gcongr
  · exact fun i _ => hnn i
  · exact hle _

/-- If `y` strictly improves `x` in the fiber, some feasible Graver step strictly improves `x`. -/
theorem exists_improving_graver_step {M : Model s m} {w : Weights m} {b : RHS s}
    {x y : Point m} (hx : x ∈ M.fiber b) (hy : y ∈ M.fiber b) (hxy : q w x < q w y) :
    ∃ g ∈ graver M, stepFeasible x g ∧ 1 < q w (applyMove x g) / q w x := by
  let d : Move m := fun i => (y i : ℤ) - (x i : ℤ)
  have hd_ker : M.A.mulVec d = 0 := by
    have hx' := (M.mem_fiber b).mp hx
    have hy' := (M.mem_fiber b).mp hy
    change M.A.mulVec ((fun i => (y i : ℤ)) - (fun i => (x i : ℤ))) = 0
    rw [Matrix.mulVec_sub, hy', hx', sub_self]
  obtain ⟨r, g, c, _, hg, hconf, _, hsum⟩ := decompose M hd_ker
  have hbound := q_ratio_le_prod_pow w hsum hconf
  have hgt : 1 < q w y / q w x := (one_lt_div (q_pos w x)).mpr hxy
  by_contra hno
  push Not at hno
  have hprod_le : ∏ l, (q w (applyMove x (g l)) / q w x) ^ c l ≤ 1 := by
    have hnn : ∀ l, 0 ≤ (q w (applyMove x (g l)) / q w x) ^ c l := fun l =>
      pow_nonneg (div_nonneg (q_pos w _).le (q_pos w _).le) _
    have hle : ∀ l, (q w (applyMove x (g l)) / q w x) ^ c l ≤ 1 := fun l =>
      pow_le_one₀ (div_nonneg (q_pos w _).le (q_pos w _).le)
        (hno (g l) (hg l) (stepFeasible_of_conformal (hconf l)))
    calc ∏ l, (q w (applyMove x (g l)) / q w x) ^ c l
        ≤ ∏ _l : Fin r, (1 : ℝ) := by
            gcongr
            · exact fun l _ => hnn l
            · exact hle _
      _ = 1 := by simp
  linarith

/-- Lemma 9.5 (ratio form): a feasible point is a global mode iff every feasible Graver step
has mass ratio at most `1`. Ties (`ratio = 1`) are preserved. -/
theorem isMode_iff_graver_ratio_le_one {M : Model s m} {w : Weights m} {b : RHS s}
    {x : Point m} (hx : x ∈ M.fiber b) :
    IsMode M w b x ↔ ∀ g ∈ graver M, stepFeasible x g → q w (applyMove x g) / q w x ≤ 1 := by
  constructor
  · rintro ⟨_, hmax⟩ g hg hf
    have hmem : applyMove x g ∈ M.fiber b := applyMove_mem_fiber hx (graver_kernel hg) hf
    exact (div_le_one (q_pos w x)).mpr (hmax _ hmem)
  · intro hloc
    refine ⟨hx, fun y hy => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨g, hg, hf, hgt⟩ := exists_improving_graver_step hx hy hlt
    exact not_lt_of_ge (hloc g hg hf) hgt

/-- Lemma 9.5 (mass comparison form). -/
theorem isMode_iff_graver_le {M : Model s m} {w : Weights m} {b : RHS s}
    {x : Point m} (hx : x ∈ M.fiber b) :
    IsMode M w b x ↔ ∀ g ∈ graver M, stepFeasible x g → q w (applyMove x g) ≤ q w x := by
  rw [isMode_iff_graver_ratio_le_one hx]
  refine forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact div_le_one (q_pos w x)

/-- Lemma 9.5 expressed via `EntropyFiber.ratio` from `Contracts.lean`. -/
theorem isMode_iff_graver_contracts_ratio_le_one {M : Model s m} {w : Weights m} {b : RHS s}
    {x : Point m} (hx : x ∈ M.fiber b) :
    IsMode M w b x ↔ ∀ g ∈ graver M, ratio w x (fun i => (x i : ℤ) + g i) ≤ 1 := by
  rw [isMode_iff_graver_ratio_le_one hx]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  unfold ratio stepFeasible applyMove
  by_cases hf : ∀ i, 0 ≤ (x i : ℤ) + g i
  · simp [hf]
  · simp [hf]

/-- Lemma 9.5 restricted to the face Graver basis `faceGraver F` (Section 9.12). -/
theorem isMode_iff_faceGraver_ratio_le_one {M : Model s m} {w : Weights m} {b : RHS s}
    (F : Face M b) {x : Point m} (hx : x ∈ M.fiber b) :
    IsMode M w b x ↔ ∀ g ∈ faceGraver F, stepFeasible x g → q w (applyMove x g) / q w x ≤ 1 := by
  rw [isMode_iff_graver_ratio_le_one hx]
  constructor
  · intro h g hg hf
    exact h g (faceGraver_subset_graver F hg) hf
  · intro h g hg hf
    exact h g (mem_faceGraver_of_stepFeasible F hx hg hf) hf

/-- Lemma 9.5 restricted to `faceGraver F` (mass comparison form). -/
theorem isMode_iff_faceGraver_le {M : Model s m} {w : Weights m} {b : RHS s}
    (F : Face M b) {x : Point m} (hx : x ∈ M.fiber b) :
    IsMode M w b x ↔ ∀ g ∈ faceGraver F, stepFeasible x g → q w (applyMove x g) ≤ q w x := by
  rw [isMode_iff_faceGraver_ratio_le_one F hx]
  refine forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact div_le_one (q_pos w x)

end
end ModeCertification

/-! ## Fixed-length exact step ratios (Section 9.13) -/

section FixedLengthRatio

variable {s m : ℕ}

/-- Single-coordinate exact step ratio without expanding full factorials (Section 9.13). -/
noncomputable def cellStepRatio (w : ℝ) (x : ℕ) (d : ℤ) : ℝ :=
  if 0 ≤ d then
    w ^ d.toNat / ∏ j ∈ Finset.range d.toNat, ((x + j + 1 : ℕ) : ℝ)
  else
    (∏ j ∈ Finset.range (-d).toNat, ((x - j : ℕ) : ℝ)) / w ^ (-d).toNat

/-- Full fixed-length step ratio across all coordinates. -/
noncomputable def stepRatio (w : Weights m) (x : Point m) (g : Move m) : ℝ :=
  ∏ i, cellStepRatio (w.val i) (x i) (g i)

theorem cellRatio_eq_cellStepRatio {w : ℝ} (hw : 0 < w) {x : ℕ} {d : ℤ}
    (hf : 0 ≤ (x : ℤ) + d) :
    cellMass w ((x : ℤ) + d).toNat / cellMass w x = cellStepRatio w x d := by
  unfold cellStepRatio
  split_ifs with hd
  · have hnat : ((x : ℤ) + d).toNat = x + d.toNat := by omega
    rw [hnat, cellRatio_up_eq hw x d.toNat]
  · have hk : (-d).toNat ≤ x := by omega
    have hnat : ((x : ℤ) + d).toNat = x - (-d).toNat := by omega
    rw [hnat, cellRatio_down_eq hw hk]

/-- For every feasible step, `q(x + g) / q(x)` equals the fixed-length product `stepRatio`. -/
theorem q_ratio_eq_stepRatio (w : Weights m) {x : Point m} {g : Move m}
    (hf : stepFeasible x g) :
    q w (applyMove x g) / q w x = stepRatio w x g := by
  simp only [q_eq_prod_cellMass, stepRatio, applyMove]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => cellRatio_eq_cellStepRatio (w.property i) (hf i)

/-- Rational version of `cellStepRatio` for rational weights (Section 9.13). -/
def cellStepRatioRat (w : ℚ) (x : ℕ) (d : ℤ) : ℚ :=
  if 0 ≤ d then
    w ^ d.toNat / ∏ j ∈ Finset.range d.toNat, ((x + j + 1 : ℕ) : ℚ)
  else
    (∏ j ∈ Finset.range (-d).toNat, ((x - j : ℕ) : ℚ)) / w ^ (-d).toNat

/-- Rational fixed-length step ratio for `RatWeights`. -/
def stepRatioRat (w : RatWeights m) (x : Point m) (g : Move m) : ℚ :=
  ∏ i, cellStepRatioRat (w.val i) (x i) (g i)

theorem cellStepRatioRat_cast (w : ℚ) (x : ℕ) (d : ℤ) :
    (cellStepRatioRat w x d : ℝ) = cellStepRatio (w : ℝ) x d := by
  unfold cellStepRatioRat cellStepRatio
  split_ifs <;> push_cast <;> rfl

theorem stepRatioRat_cast (w : RatWeights m) (x : Point m) (g : Move m) :
    (stepRatioRat w x g : ℝ) = stepRatio w.toReal x g := by
  unfold stepRatioRat stepRatio
  push_cast
  exact Finset.prod_congr rfl fun i _ => cellStepRatioRat_cast (w.val i) (x i) (g i)

/-- Mode certification for rational weights using the exact rational fixed-length ratio. -/
theorem isMode_iff_graver_stepRatioRat_le_one {M : Model s m} {w : RatWeights m} {b : RHS s}
    {x : Point m} (hx : x ∈ M.fiber b) :
    IsMode M w.toReal b x ↔ ∀ g ∈ graver M, stepFeasible x g → stepRatioRat w x g ≤ 1 := by
  rw [isMode_iff_graver_ratio_le_one hx]
  refine forall_congr' fun g => forall_congr' fun _ => forall_congr' fun hf => ?_
  rw [q_ratio_eq_stepRatio w.toReal hf, ← stepRatioRat_cast]
  exact_mod_cast Iff.rfl

end FixedLengthRatio

end EntropyFiber.Graver
