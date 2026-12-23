module
public import EntropyFiber.Circuits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test
open Circuits Matrix

/-- Columns (1,0), (1,1), (1,2). -/
def line : Model 2 3 := ⟨!![1,1,1; 0,1,2], 0, by decide⟩

theorem line_face (F : Face line ![2,1]) : F.I = Finset.univ := by
  rw [Model.face_unique F]
  decide +kernel

theorem line_kernel {F : Face line ![2,1]} {g : Move 3} :
    F.kernel g ↔ g 0 = g 2 ∧ g 1 = -2 * g 2 := by
  have h : line.A *ᵥ g = 0 ↔ g 0 + g 1 + g 2 = 0 ∧ g 1 + 2 * g 2 = 0 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [line, mulVec, dotProduct, Fin.sum_univ_three]
  rw [Face.kernel, h]
  simp only [line_face F, Finset.mem_univ, not_true_eq_false, false_implies, implies_true, and_true]
  omega

/-- The only directions are (1,-2,1) and its negative, so C_I = 2. -/
theorem line_circuit (F : Face line ![2,1]) : Circuit F ![1,-2,1] := by
  refine ⟨line_kernel.mpr (by decide), by decide, by decide, fun h hh h0 _ i hi => ?_⟩
  rw [line_kernel] at hh
  refine absurd (funext fun j => ?_) h0
  fin_cases i <;> fin_cases j <;> simp_all

theorem line_max (F : Face line ![2,1]) : CircuitMax F 2 := by
  refine ⟨fun g hg i => ?_, _, line_circuit F, 1, by decide⟩
  have hk := line_kernel.mp hg.1
  have hd : (g 2).natAbs ∣ 1 := by
    rw [← hg.2.2.1]
    refine Finset.dvd_gcd fun j _ => ?_
    fin_cases j
    · simp [hk.1]
    · simp [hk.2, Int.natAbs_mul]
    · simp
  have := Nat.dvd_one.mp hd
  fin_cases i
  · simp [hk.1, this]
  · simp [hk.2, Int.natAbs_mul, this]
  · simp [this]

/-- A doubled circuit fails primitivity. -/
theorem doubled (F : Face line ![2,1]) : ¬Circuit F ![2,-4,2] := fun h =>
  absurd h.2.2.1 (by decide)

/-- Only a total row. -/
def total : Model 1 3 := ⟨!![1,1,1], 0, by decide⟩

theorem total_face (F : Face total ![1]) : F.I = Finset.univ := by
  rw [Model.face_unique F]
  decide +kernel

theorem total_kernel {F : Face total ![1]} {g : Move 3} :
    F.kernel g ↔ g 0 + g 1 + g 2 = 0 := by
  have h : total.A *ᵥ g = 0 ↔ g 0 + g 1 + g 2 = 0 := by
    rw [funext_iff]
    simp [total, mulVec, dotProduct, Fin.sum_univ_three]
  rw [Face.kernel, h]
  simp [total_face F]

/-- Primitive, but its support contains that of (1,0,-1). -/
theorem not_minimal (F : Face total ![1]) : ¬Circuit F ![1,1,-2] := fun h => by
  have := h.2.2.2 ![1,0,-1] (total_kernel.mpr (by decide)) (by decide) (by decide) 1 (by decide)
  exact absurd this (by decide)

/-- A nonintegral vector: at most r pieces and no cancellation. -/
theorem fractional (F : Face total ![1]) : ∃ n ≤ F.dim, ∃ (c : Fin n → Move 3) (t : Fin n → ℝ),
    (∀ l, Circuit F (c l)) ∧ (∀ l, 0 < t l) ∧
    ∀ i, |(![1/2, 1/3, -5/6] : Fin 3 → ℝ) i| = ∑ l, t l * |(c l i : ℝ)| := by
  have hv : (![1/2, 1/3, -5/6] : Fin 3 → ℝ) ∈ kernel F := by
    refine mem_kernel.mpr ⟨?_, by simp [total_face F]⟩
    funext i
    fin_cases i
    norm_num [total, mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨n, hn, c, t, hc, ht, _, hs, he⟩ := decompose hv
  exact ⟨n, hn, c, t, hc, ht, abs_eq hs he⟩

/-- Zero needs no circuit, also when the kernel is trivial. -/
theorem zero_vector {F : Face line ![2,0]} : (0 : Fin 3 → ℝ) ∈ kernel F ∧
    ∀ g, ¬Circuit F g := by
  refine ⟨(kernel F).zero_mem, fun g hg => hg.2.1 ?_⟩
  have hI : F.I = {0} := by
    rw [Model.face_unique F]
    decide +kernel
  have h1 : g 1 = 0 := hg.1.2 1 (by simp [hI])
  have h2 : g 2 = 0 := hg.1.2 2 (by simp [hI])
  have h := congrFun hg.1.1 0
  simp [line, mulVec, dotProduct, Fin.sum_univ_three, h1, h2] at h
  funext i
  fin_cases i <;> simp [h, h1, h2]

end EntropyFiber.Test
