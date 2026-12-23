module
public import EntropyFiber.Envelope
public import EntropyFiber.Test.Ray
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test
noncomputable section

/-- Opposite signs break the product bound: the two moves cancel at (1,1). -/
theorem cancellation : ratio (one 2) ![1,1] (fun h => (![1,1] : Point 2) h + (![1,-1] h + ![-1,1] h)) = 1 ∧
    ratio (one 2) ![1,1] (fun h => (![1,1] : Point 2) h + ![1,-1] h) *
      ratio (one 2) ![1,1] (fun h => (![1,1] : Point 2) h + ![-1,1] h) = 1 / 4 := by
  constructor
  · rw [ratio, ite_eq_left (by intro h; fin_cases h <;> simp)]
    simp [q, Fin.prod_univ_two, one]
  · rw [ratio, ratio, ite_eq_left (by intro h; fin_cases h <;> simp),
      ite_eq_left (by intro h; fin_cases h <;> simp)]
    norm_num [q, Fin.prod_univ_two, one, Nat.factorial]

/-- Section 11.15, from the widths checked in the tests of Ray. -/
theorem strip_total : 2 ^ 2 * (4 * (Ray.width (one 12) strip diagonal 1 *
    Ray.width (one 12) strip horizontal 1) + 2 * Ray.width (one 12) strip horizontal 1 ^ 2) =
    1081344 := by
  rw [diagonal_width, horizontal_width]; norm_num

/-! Two cells with a fixed total. Both labels contain the mode, and one ray may be blocked. -/

def pair : Model 1 2 := ⟨!![1,1], 0, by intro i; fin_cases i <;> rfl⟩

def tot (n : ℕ) : RHS 1 := fun _ => n

theorem pair_mem {n : ℕ} {x : Point 2} : x ∈ pair.fiber (tot n) ↔ x 0 + x 1 = n := by
  rw [Model.mem_fiber, Model.feasible]
  constructor
  · intro h
    have := congrFun h 0
    simp [pair, tot, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    omega
  · intro h
    funext i
    fin_cases i
    simp [pair, tot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    omega

def pairFace (n : ℕ) (hn : 0 < n) : Face pair (tot n) :=
  have hx : pair.realFeasible (tot n) (fun _ => (n : ℝ) / 2) := by
    refine ⟨fun _ => by positivity, ?_⟩
    funext i
    fin_cases i
    simp [pair, tot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  { I := Finset.univ
    inhabited := ⟨_, hx⟩
    active := fun i => ⟨fun _ => ⟨_, hx, by positivity⟩, fun _ => Finset.mem_univ _⟩ }

theorem pair_dim (n : ℕ) (hn : 0 < n) : (pairFace n hn).dim = 1 := by
  have h₁ : (Matrix.of fun i (j : ↥(pairFace n hn).I) => (pair.A i j.val : ℝ)).rank = 1 := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_height
        (Matrix.of fun i (j : ↥(pairFace n hn).I) => (pair.A i j.val : ℝ))
    · rw [Nat.one_le_iff_ne_zero]
      intro h
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
      have := congrFun (LinearMap.congr_fun h (Pi.single ⟨0, Finset.mem_univ _⟩ 1)) 0
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at this
      simp [pair] at this
  rw [Face.dim, h₁]
  simp [pairFace]

def pairRay (j : Fin 2) : Move 2 := if j = 0 then ![1,-1] else ![-1,1]

theorem pair_kernel {n : ℕ} {hn : 0 < n} {g : Move 2} :
    (pairFace n hn).kernel g ↔ g 0 + g 1 = 0 := by
  constructor
  · intro h
    simpa [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h.1 0
  · intro h
    refine ⟨?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
    funext i
    fin_cases i
    simpa [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

def pairFan (n : ℕ) (hn : 0 < n) : Fan (pairFace n hn) :=
  have hd := pair_dim n hn
  have i₀ : Fin (pairFace n hn).dim := ⟨0, by omega⟩
  have sub : Subsingleton (Fin (pairFace n hn).dim) := by rw [hd]; infer_instance
  { count := 2
    ray := fun j _ => pairRay j
    kernel := fun j _ => by rw [pair_kernel]; fin_cases j <;> simp [pairRay]
    compatible := fun j _ _ h => mul_self_nonneg _
    basis := fun j g hg => by
      rw [pair_kernel] at hg
      refine ⟨fun _ => pairRay j 0 * g 0, fun h => ?_, fun z hz => funext fun i => ?_⟩
      · rw [Fintype.sum_subsingleton _ i₀]
        fin_cases j <;> fin_cases h <;> simp [pairRay] <;> omega
      · have := hz 0
        rw [Fintype.sum_subsingleton _ i] at this
        fin_cases j <;> simp [pairRay] at this ⊢ <;> omega
    cover := fun g hg => by
      rw [pair_kernel] at hg
      rcases le_total 0 (g 0) with h | h
      · refine ⟨0, fun _ => (g 0).toNat, fun i => ?_⟩
        rw [Fintype.sum_subsingleton _ i₀]
        fin_cases i <;> simp [pairRay] <;> omega
      · refine ⟨1, fun _ => (g 1).toNat, fun i => ?_⟩
        rw [Fintype.sum_subsingleton _ i₀]
        fin_cases i <;> simp [pairRay] <;> omega }

/-- The label with ray (1,-1). -/
def first (n : ℕ) (hn : 0 < n) : Fin (pairFan n hn).count := (0 : Fin 2)

theorem pairRay_le : ∀ j h, (pairRay j h).natAbs ≤ 1 := by decide

theorem q_one_le (x : Point 2) : q (one 2) x ≤ 1 := by
  simp only [q, one, one_pow, Fin.prod_univ_two]
  have h (a : ℕ) : (1 : ℝ) / a.factorial ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_pos a)
  exact (mul_le_mul (h _) (h _) (by positivity) zero_le_one).trans_eq (one_mul 1)

theorem pair_mode {n : ℕ} {y : Point 2} (h : y 0 + y 1 = n) (h' : ∀ i, y i ≤ 1) :
    IsMode pair (one 2) (tot n) y := by
  refine ⟨pair_mem.mpr h, fun z _ => (q_one_le z).trans_eq ?_⟩
  have h (i) : (y i).factorial = 1 := by have := h' i; interval_cases y i <;> rfl
  simp [q, one, h]

/-- D₀ = 64 and s = 1 on both rays. Hence V = 64 and W = 256, also when a ray is blocked. -/
theorem pair_total {n : ℕ} (hn : 0 < n) {y : Point 2} (h : y 0 + y 1 = n) (h' : ∀ i, y i ≤ 1) :
    (∀ j, (Ray.widths (pairFan n hn) (one 2) y 1).volume j = 64) ∧
    (Ray.widths (pairFan n hn) (one 2) y 1).total = 256 := by
  have hv : ∀ j, (Ray.widths (pairFan n hn) (one 2) y 1).volume j = 64 := by
    intro j
    have side : ∀ i, (Ray.widths (pairFan n hn) (one 2) y 1).n j i = 64 := by
      intro i
      have hr := Ray.rho_le_one ((pairFan n hn).kernel j i) (pair_mode h h')
      have h0 : (pairFan n hn).ray j i 0 ≠ 0 := by
        show pairRay j 0 ≠ 0
        unfold pairRay
        split <;> simp
      have hM := Ray.minCount_le (y := y) h0
      have := h' 0
      show 2 ^ Ray.widthExp (one 2) y ((pairFan n hn).ray j i) 1 = 64
      rw [Ray.widthExp, mult_one, Ray.short hr (by omega)]
      norm_num
    rw [Widths.volume, Finset.prod_congr rfl fun i _ => side i]
    simp [pair_dim]
  refine ⟨hv, ?_⟩
  rw [Widths.total, Finset.sum_congr rfl fun j _ => hv j, pair_dim, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Total two: Z = 1/2 + 1 + 1/2, and the mode carries both labels. -/
theorem pair_two : relMass pair (one 2) (tot 2) ![1,1] = 2 ∧
    (pairFan 2 two_pos).multiplicity 0 = 2 := by
  refine ⟨?_, (pairFan 2 two_pos).origin⟩
  have hf : pair.fiber (tot 2) = {![0,2], ![1,1], ![2,0]} := by
    ext x
    rw [pair_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  rw [relMass, hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [q, Fin.prod_univ_two, one, Nat.factorial]

/-- Total one at (1,0): label 0 contains only the mode in the support, V stays 64. -/
theorem pair_blocked (k : Point (pairFace 1 one_pos).dim) (hk : k ≠ 0) :
    (pairFan 1 one_pos).rel (one 2) ![1,0] (first 1 one_pos) k = 0 := by
  refine le_antisymm (not_lt.mp fun h => hk (funext fun i => ?_)) (Fan.rel_nonneg _ _ _)
  have sub : Subsingleton (Fin (pairFace 1 one_pos).dim) := by rw [pair_dim]; infer_instance
  have := (Fan.rel_pos_iff _).mp h 1
  rw [shifted, Fintype.sum_subsingleton _ i] at this
  simp [pairFan, pairRay, first] at this
  simpa using this

/-- The public bounds apply to this fan with its largest entry 1. -/
theorem pair_envelope : (2 : ℝ) ≤ (Ray.widths (pairFan 2 two_pos) (one 2) ![1,1] 1).total ∧
    (64 : ℝ) ≤ coneLoss 2 1 1 * 2 := by
  have hy : IsMode pair (one 2) (tot 2) ![1,1] :=
    pair_mode rfl (by intro i; fin_cases i <;> simp)
  have hG : ∀ j i h, ((pairFan 2 two_pos).ray j i h).natAbs ≤ 1 := fun j _ h => pairRay_le j h
  obtain ⟨h₁, h₂, -⟩ := envelope hG hy
  have hv := (pair_total two_pos (y := ![1,1]) rfl (by intro i; fin_cases i <;> simp)).1 (first 2 two_pos)
  have := h₁ (first 2 two_pos)
  rw [hv, pair_two.1, pair_dim] at this
  rw [pair_two.1] at h₂
  exact ⟨h₂, by exact_mod_cast this⟩

end
end EntropyFiber.Test
