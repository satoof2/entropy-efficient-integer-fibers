module
public import EntropyFiber.Triangulation
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test

/-- Chapter 10: u+v=(1,1,-2), u-v=(1,-1,0) form a basis of the real plane. -/
theorem real_plane_basis (x y z : ℝ) (h : x + y + z = 0) :
    ∃! p : ℝ × ℝ, p.1 + p.2 = x ∧ p.1 - p.2 = y ∧ -2 * p.1 = z := by
  refine ⟨((x+y)/2,(x-y)/2), ?_, ?_⟩
  · dsimp
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a,b⟩ ⟨h1,h2,_⟩
    dsimp at *
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

/-- The lattice vector u=(1,0,-1) cannot be reached with integer coefficients. -/
theorem missing_lattice_point :
    (1 : ℤ) + 0 + (-1) = 0 ∧
    ¬ ∃ a b : ℤ, a + b = 1 ∧ a - b = 0 ∧ -2 * a = -1 := by
  constructor
  · decide
  · rintro ⟨a,b,ha,hb,_⟩
    omega

end EntropyFiber.Test
