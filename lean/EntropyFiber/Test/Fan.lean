module
public import EntropyFiber.Fan
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section
namespace EntropyFiber.Test
open Matrix Triangulation

/-- The index-two cone in Chapter 10 and the ray through its missing point. -/
theorem split_index_two :
    let A : Square 2 := !![1,1; 0,2]
    let p : Fin 2 → ℤ := ![1,1]
    A.det = 2 ∧ A *ᵥ ![1,1] = (2 : ℤ) • p ∧ Primitive p ∧
    (A.updateCol 0 p).det = 1 ∧ (A.updateCol 1 p).det = 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [det_fin_two]
  · ext i; fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]
  · intro a ha hd
    have h : a ∣ 1 := hd 0
    exact le_antisymm (Int.le_of_dvd (by decide) h) ha
  · norm_num [det_fin_two,updateCol_apply]
  · norm_num [det_fin_two,updateCol_apply]

end EntropyFiber.Test
