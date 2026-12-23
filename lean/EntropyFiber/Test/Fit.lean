module
public import EntropyFiber.Fit
public import EntropyFiber.Test.Envelope
public import EntropyFiber.Test.Faces
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test.Fits
open Matrix

/-- Two cells with total n share it in proportion to arbitrary real weights. -/
theorem pair_fit (n : ℕ) (hn : 0 < n) (w : Weights 2) (f : Fit (pairFace n hn) w) (i : Fin 2) :
    f.a i = n * w.val i / (w.val 0 + w.val 1) := by
  have h0 := w.property 0
  have h1 := w.property 1
  have hW : 0 < w.val 0 + w.val 1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let g : Fit (pairFace n hn) w := Fit.ofStationary (a := fun i => n * w.val i / (w.val 0 + w.val 1))
    ⟨fun i => div_nonneg (mul_nonneg hn'.le (w.property i).le) hW.le, by
      funext j
      fin_cases j
      simp [pair, tot, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp⟩
    (fun i _ => div_pos (mul_pos hn' (w.property i)) hW)
    (fun c hc _ => by
      have e : ∀ i, (n * w.val i / (w.val 0 + w.val 1)) / w.val i = n / (w.val 0 + w.val 1) := by
        intro i
        have := (w.property i).ne'
        field_simp
      have hs : c 0 + c 1 = 0 := by
        simpa [pair, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      change ∑ i : Fin 2, _ = 0
      simp only [e]
      rw [← Finset.sum_mul, Fin.sum_univ_two, hs, zero_mul])
  exact congrFun (Fit.unique f g) i

/-- Section 8.8 with r = 1: weights (n,1). -/
theorem sharp (n : ℕ) (hn : 0 < n) (w : Weights 2) (hw : w.val = ![(n : ℝ), 1])
    (f : Fit (pairFace n hn) w) : (n : ℝ) - f.a 0 = n / (n + 1) := by
  rw [pair_fit, hw]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  simp
  field_simp
  ring

/-- The boundary point (n,0) is never the fit, however small the second weight is. -/
theorem boundary (n : ℕ) (hn : 0 < n) (w : Weights 2) (f : Fit (pairFace n hn) w) :
    f.a ≠ ![(n : ℝ), 0] := fun h => by
  have := f.pos (i := 1) (Finset.mem_univ 1)
  simp [h] at this

def forcedFace : Face path ![2,0] := path.face ![2,0] (by rw [Model.vertices]; decide +kernel)

/-- A forced zero stays outside the support, where the logarithm is never used. -/
theorem forced_fit (w : Weights 3) (f : Fit forcedFace w) : f.a = ![2, 0, 0] := by
  have hI : forcedFace.I = {0} := forced.1
  have h1 := f.zero_off (i := 1) (by rw [hI]; decide)
  have h2 := f.zero_off (i := 2) (by rw [hI]; decide)
  have hs := Model.real_sum f.feasible
  rw [Fin.sum_univ_three, h1, h2] at hs
  have : f.a 0 = 2 := by simpa [Model.N, path] using hs
  funext i
  fin_cases i <;> simp [this, h1, h2]

/-- The fit exists with full support although the fiber is empty. -/
theorem hole_fit (w : Weights 3) (F : Face holes ![1,1]) :
    (∀ i, 0 < (F.fit w).a i) ∧ holes.fiber ![1,1] = ∅ :=
  ⟨fun i => (F.fit w).pos (by rw [hole_face F]; exact Finset.mem_univ i), hole.2⟩

/-- Its circuit (-1,3,-2) gives the equation a₁³ w₀ w₂² = w₁³ a₀ a₂². -/
theorem hole_binomial (w : Weights 3) (F : Face holes ![1,1]) :
    ((F.fit w).a 1 / w.val 1) ^ 3 =
      ((F.fit w).a 0 / w.val 0) * ((F.fit w).a 2 / w.val 2) ^ 2 := by
  have hI := hole_face F
  have h := (F.fit w).binomial (g := ![-1,3,-2]) ⟨by decide, fun i hi => by simp [hI] at hi⟩
  have hp : ∀ i, 0 < (F.fit w).a i / w.val i := fun i =>
    div_pos ((hole_fit w F).1 i) (w.property i)
  have p0 := (hp 0).ne'
  have p2 := (hp 2).ne'
  rw [hI, Fin.prod_univ_three] at h
  generalize (F.fit w).a 0 / w.val 0 = x at *
  generalize (F.fit w).a 1 / w.val 1 = y at *
  generalize (F.fit w).a 2 / w.val 2 = z at *
  simp only [cons_val_zero, cons_val_one, cons_val] at h
  have e1 : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
  have e3 : y ^ (3 : ℤ) = y ^ 3 := by norm_cast
  have e2 : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by rw [_root_.zpow_neg]; norm_cast
  rw [e1, e3, e2] at h
  field_simp at h
  linarith

def zeroFace : Face path ![0,0] := path.face ![0,0] (by rw [Model.vertices]; decide +kernel)

/-- Empty support: the fit is the origin and the objective is identically zero. -/
theorem empty_fit (w : Weights 3) (f : Fit zeroFace w) :
    zeroFace.I = ∅ ∧ f.a = 0 ∧ ∀ x, phi zeroFace w x = 0 := by
  have hI : zeroFace.I = ∅ := zero_total.2.2.2.1
  exact ⟨hI, (f.empty hI).1, (f.empty hI).2.2⟩

end EntropyFiber.Test.Fits
