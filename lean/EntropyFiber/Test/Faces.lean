module
public import EntropyFiber.Faces
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace EntropyFiber.Test

/-! The tests below evaluate the integer decision itself in the kernel. -/

/-- The total row twice. The second equation is redundant in the matrix, not in the data. -/
def twice : Model 2 2 := ⟨!![1,1; 1,1], 0, by decide⟩

theorem redundant_rows : twice.vertices ![1,2] = ∅ ∧
    twice.vertices ![1,1] = {{0}, {1}} ∧ twice.active ![1,1] = Finset.univ := by
  decide +kernel

/-- Dropping the dependent row would accept the inconsistent data. -/
theorem inconsistent : (¬∃ x, twice.realFeasible ![1,2] x) ∧
    ∃ x, (⟨!![1,1], 0, by decide⟩ : Model 1 2).realFeasible ![1] x := by
  rw [Model.feasible_iff, Model.feasible_iff]
  decide +kernel

/-- Section 9.2: columns (1,0), (1,2), (1,3). -/
def holes : Model 2 3 := ⟨!![1,1,1; 0,2,3], 0, by decide⟩

theorem hole_vertices : holes.vertices ![1,1] = {{0,1}, {0,2}} ∧
    holes.vertex ![1,1] {0,1} = ![1/2,1/2,0] ∧ holes.vertex ![1,1] {0,2} = ![2/3,0,1/3] ∧
    holes.active ![1,1] = Finset.univ ∧ holes.center ![1,1] = ![7/12,1/4,1/6] := by
  decide +kernel

/-- Real feasibility with full support and an empty fiber. -/
theorem hole : (∃ x, holes.realFeasible ![1,1] x) ∧ holes.fiber ![1,1] = ∅ := by
  constructor
  · rw [Model.feasible_iff, hole_vertices.1]
    decide
  · decide +kernel

/-- Columns (1,0), (1,1), (1,2). The second margin zero forces two cells to zero. -/
def path : Model 2 3 := ⟨!![1,1,1; 0,1,2], 0, by decide⟩

theorem forced : path.active ![2,0] = {0} ∧ path.fiber ![2,0] = {![2,0,0]} ∧
    path.active ![2,1] = Finset.univ := by
  decide +kernel

/-- Total zero: the other equations still decide. All seven independent sets give the origin.
Negative totals are infeasible. -/
theorem zero_total : path.vertices ![0,1] = ∅ ∧ (path.vertices ![0,0]).card = 7 ∧
    (∀ S ∈ path.vertices ![0,0], path.vertex ![0,0] S = 0) ∧
    path.active ![0,0] = ∅ ∧ path.fiber ![0,0] = {0} ∧ path.vertices ![-1,0] = ∅ := by
  decide +kernel

/-- One real point with nonintegral coordinates: the determinant does not divide the numerators. -/
def single : Model 2 2 := ⟨!![1,1; 0,2], 0, by decide⟩

theorem divisibility : single.vertices ![1,1] = {{0,1}} ∧ single.gram {0,1} = 4 ∧
    single.num ![1,1] {0,1} ⟨0, by decide⟩ = 2 ∧ single.num ![1,1] {0,1} ⟨1, by decide⟩ = 2 ∧
    single.fiber ![1,1] = ∅ := by
  decide +kernel

/-- Every face of the model has the computed support. -/
theorem hole_face (F : Face holes ![1,1]) : F.I = Finset.univ := by
  rw [Model.face_unique F, hole_vertices.2.2.2.1]

end EntropyFiber.Test
