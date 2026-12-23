module

public import EntropyFiber.Faces
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber
open Matrix
variable {s m : ℕ}

/-! ## One coordinate of the objective -/

/-- t log(t/w) - t, with value zero at zero. -/
noncomputable def Fit.cell (w t : ℝ) : ℝ := t * Real.log (t / w) - t

@[simp] theorem Fit.cell_zero (w : ℝ) : Fit.cell w 0 = 0 := by simp [Fit.cell]

theorem Fit.cell_eq {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Fit.cell w t = t * Real.log t - t * Real.log w - t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Fit.cell, Real.log_div ht hw.ne']; ring

/-- The extension by zero is continuous also at the boundary. -/
theorem Fit.cell_continuous {w : ℝ} (hw : 0 < w) : Continuous (Fit.cell w) := by
  rw [show Fit.cell w = fun t => t * Real.log t - t * Real.log w - t from funext (Fit.cell_eq hw)]
  exact (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub continuous_id

theorem Fit.cell_convex {w : ℝ} (hw : 0 < w) : ConvexOn ℝ (Set.Ici 0) (Fit.cell w) := by
  refine ⟨convex_Ici 0, fun x hx y hy t u ht hu h => ?_⟩
  have := Real.convexOn_mul_log.2 hx hy ht hu h
  simp only [smul_eq_mul] at this ⊢
  rw [Fit.cell_eq hw, Fit.cell_eq hw, Fit.cell_eq hw]
  linarith

/-- The error of the tangent at a. -/
noncomputable def Fit.excess (a x : ℝ) : ℝ := x * Real.log (x / a) - x + a

theorem Fit.excess_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ Fit.excess a x := by
  have h := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log (div_nonneg hx ha.le)) ha.le
  have e : a * (x / a) = x := by field_simp
  rw [mul_sub, mul_one, e, ← mul_assoc, e] at h
  unfold Fit.excess; linarith

theorem Fit.excess_eq_zero {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : Fit.excess a x = 0 ↔ x = a := by
  constructor
  · intro h
    by_contra hne
    have h' := mul_lt_mul_of_pos_left (Real.self_sub_one_lt_mul_log (div_nonneg hx ha.le)
      (fun e => hne ((div_eq_one_iff_eq ha.ne').mp e))) ha
    have e : a * (x / a) = x := by field_simp
    rw [mul_sub, mul_one, e, ← mul_assoc, e] at h'
    unfold Fit.excess at h; linarith
  · rintro rfl; simp [Fit.excess, ha.ne']

theorem Fit.cell_tangent {w a : ℝ} (hw : 0 < w) (ha : 0 < a) (x : ℝ) :
    Fit.cell w x = Fit.cell w a + (x - a) * Real.log (a / w) + Fit.excess a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [Fit.cell, Fit.excess, zero_mul]; ring
  · unfold Fit.cell Fit.excess
    rw [Real.log_div hx hw.ne', Real.log_div hx ha.ne', Real.log_div ha.ne' hw.ne']; ring

theorem Fit.cell_hasDerivAt {w a : ℝ} (hw : 0 < w) (ha : 0 < a) :
    HasDerivAt (Fit.cell w) (Real.log (a / w)) a := by
  rw [show Fit.cell w = fun t => t * Real.log t - t * Real.log w - t from funext (Fit.cell_eq hw),
    Real.log_div ha.ne' hw.ne']
  have := ((Real.hasDerivAt_mul_log ha.ne').sub ((hasDerivAt_id a).mul_const (Real.log w))).sub
    (hasDerivAt_id a)
  refine this.congr_deriv ?_
  ring

namespace Face
variable {A : Model s m} {b : RHS s} (F : Face A b) (w : Weights m)

theorem phi_eq (x : Fin m → ℝ) : phi F w x = ∑ i ∈ F.I, Fit.cell (w.val i) (x i) := rfl

theorem phi_continuous : Continuous (phi F w) :=
  continuous_finsetSum _ fun i _ => (Fit.cell_continuous (w.property i)).comp (continuous_apply i)

/-- The continuous objective attains its minimum on the compact feasible set. -/
theorem exists_fit : Nonempty (Fit F w) := by
  obtain ⟨a, ha, h⟩ := Model.polytope_compact.exists_isMinOn F.inhabited
    (F.phi_continuous w).continuousOn
  exact ⟨⟨a, ha, fun x hx => h hx⟩⟩

noncomputable def fit : Fit F w := (F.exists_fit w).some

/-- Moving from a towards u. Each coordinate leaving zero contributes a term t log t. -/
theorem phi_segment {a u : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, 0 ≤ u i) {t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1) : phi F w ((1 - t) • a + t • u) ≤ phi F w a +
      t * (phi F w u - phi F w a + (∑ i ∈ F.I with a i = 0, u i) * Real.log t) := by
  have key : ∀ i, Fit.cell (w.val i) (((1 - t) • a + t • u) i) ≤ Fit.cell (w.val i) (a i) +
      t * (Fit.cell (w.val i) (u i) - Fit.cell (w.val i) (a i) +
        (if a i = 0 then u i else 0) * Real.log t) := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split
    · next hi =>
      rw [hi, mul_zero, zero_add, Fit.cell_zero]
      rcases (hu i).eq_or_lt with h | h
      · simp [← h]
      · rw [Fit.cell_eq (w.property i), Fit.cell_eq (w.property i), Real.log_mul h0.ne' h.ne']
        exact le_of_eq (by ring)
    · have := (Fit.cell_convex (w.property i)).2 (ha i) (hu i) (sub_nonneg.mpr h1) h0.le (by ring)
      simp only [smul_eq_mul] at this
      linarith
  rw [phi_eq, phi_eq, phi_eq, Finset.sum_filter]
  calc _ ≤ _ := Finset.sum_le_sum fun i _ => key i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_mul]

end Face

/-! ## The minimum point -/

namespace Fit
variable {A : Model s m} {b : RHS s} {F : Face A b} {w : Weights m} (f : Fit F w)

theorem zero_off {i : Fin m} (hi : i ∉ F.I) : f.a i = 0 := F.zero_off f.feasible hi

/-- Lemma 8.2, first part. The minimum is positive on the whole support. -/
theorem pos {i : Fin m} (hi : i ∈ F.I) : 0 < f.a i := by
  by_contra hn
  have hz : f.a i = 0 := le_antisymm (not_lt.mp hn) (f.feasible.1 i)
  obtain ⟨u, hu, hp, -⟩ := F.interior
  set U := ∑ j ∈ F.I with f.a j = 0, u j with hU
  have hUpos : 0 < U := Finset.sum_pos (fun j hj => hp j (Finset.mem_filter.mp hj).1)
    ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩⟩
  set K := phi F w u - phi F w f.a with hK
  have hK0 : 0 ≤ K := sub_nonneg.mpr (f.minimum u hu)
  set t := Real.exp (-((K + 1) / U)) with ht
  have h0 : 0 < t := Real.exp_pos _
  have h1 : t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h := F.phi_segment w f.feasible.1 hu.1 h0 h1
  have hm := f.minimum _ (Model.polytope_convex f.feasible hu (sub_nonneg.mpr h1) h0.le (by ring))
  rw [← hU, ← hK, ht, Real.log_exp] at h
  have e : K + U * -((K + 1) / U) = -1 := by field_simp; ring
  rw [e, ← ht] at h
  linarith

theorem pos_iff {i : Fin m} : 0 < f.a i ↔ i ∈ F.I :=
  ⟨fun h => (F.active i).mpr ⟨_, f.feasible, h⟩, f.pos⟩

/-- Lemma 8.2, second part. Every real kernel direction supported on the face is orthogonal to
the logarithms; no sign or integrality is needed. -/
theorem stationary {c : Fin m → ℝ} (hc : (A.A.map Int.cast) *ᵥ c = 0) (h0 : ∀ i ∉ F.I, c i = 0) :
    ∑ i ∈ F.I, c i * Real.log (f.a i / w.val i) = 0 := by
  obtain ⟨δ, hδ, h⟩ := F.move f.feasible (fun i hi => f.pos hi) hc h0
  have hd : HasDerivAt (fun t : ℝ => phi F w (f.a + t • c))
      (∑ i ∈ F.I, c i * Real.log (f.a i / w.val i)) 0 := by
    simp only [Face.phi_eq]
    refine HasDerivAt.fun_sum fun i hi => ?_
    have line : HasDerivAt (fun t : ℝ => (f.a + t • c) i) (c i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (f.a i)
    have hcell : HasDerivAt (Fit.cell (w.val i)) (Real.log (f.a i / w.val i))
        ((f.a + (0 : ℝ) • c) i) := by simpa using Fit.cell_hasDerivAt (w.property i) (f.pos hi)
    exact (hcell.comp (0 : ℝ) line).congr_deriv (mul_comm _ _)
  refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [zero_smul, add_zero]
  exact f.minimum _ (h t (by simpa using (Metric.mem_ball.mp ht).le))

/-- The form used for integer moves, summed over all cells. -/
theorem stationary_move {g : Move m} (hg : F.kernel g) :
    ∑ i, (g i : ℝ) * Real.log (f.a i / w.val i) = 0 := by
  have hc : (A.A.map Int.cast) *ᵥ (fun i => (g i : ℝ)) = 0 := by
    funext i
    have := congrFun hg.1 i
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at this ⊢
    exact_mod_cast this
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hg.2 i hi]).symm.trans
    (f.stationary hc fun i hi => by simp [hg.2 i hi])

/-- The equations without logarithms. -/
theorem binomial {g : Move m} (hg : F.kernel g) :
    ∏ i ∈ F.I, (f.a i / w.val i) ^ g i = 1 := by
  have hp : ∀ i ∈ F.I, 0 < f.a i / w.val i := fun i hi => div_pos (f.pos hi) (w.property i)
  refine Real.eq_one_of_pos_of_log_eq_zero (Finset.prod_pos fun i hi => zpow_pos (hp i hi) _) ?_
  rw [Real.log_prod fun i hi => (zpow_pos (hp i hi) _).ne']
  simp only [Real.log_zpow]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hg.2 i hi]).trans
    (f.stationary_move hg)

/-- The objective gap is a sum of nonnegative one-Fit.cell errors. -/
theorem gap_of_stationary {a x : Fin m → ℝ} (ha : A.realFeasible b a) (hx : A.realFeasible b x)
    (hp : ∀ i ∈ F.I, 0 < a i) (h : ∀ c : Fin m → ℝ, (A.A.map Int.cast) *ᵥ c = 0 →
      (∀ i ∉ F.I, c i = 0) → ∑ i ∈ F.I, c i * Real.log (a i / w.val i) = 0) :
    phi F w x = phi F w a + ∑ i ∈ F.I, Fit.excess (a i) (x i) := by
  have hc := h (x - a) (by rw [mulVec_sub, hx.2, ha.2, sub_self])
    fun i hi => by simp [F.zero_off hx hi, F.zero_off ha hi]
  simp only [Pi.sub_apply] at hc
  rw [Face.phi_eq, Face.phi_eq, Finset.sum_congr rfl fun i hi =>
    Fit.cell_tangent (w.property i) (hp i hi) (x i), Finset.sum_add_distrib, Finset.sum_add_distrib, hc,
    add_zero]

theorem gap {x : Fin m → ℝ} (hx : A.realFeasible b x) :
    phi F w x = phi F w f.a + ∑ i ∈ F.I, Fit.excess (f.a i) (x i) :=
  gap_of_stationary f.feasible hx (fun _ hi => f.pos hi) fun _ => f.stationary

/-- Any other feasible point is strictly worse. -/
theorem lt_of_ne {x : Fin m → ℝ} (hx : A.realFeasible b x) (hne : x ≠ f.a) :
    phi F w f.a < phi F w x := by
  refine lt_of_le_of_ne (f.minimum x hx) fun h => hne (funext fun i => ?_)
  by_cases hi : i ∈ F.I
  · have hs : ∑ i ∈ F.I, Fit.excess (f.a i) (x i) = 0 := by linarith [f.gap hx]
    exact (Fit.excess_eq_zero (f.pos hi) (hx.1 i)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j hj => Fit.excess_nonneg (f.pos hj) (hx.1 j)).mp hs i hi)
  · rw [F.zero_off hx hi, f.zero_off hi]

theorem unique (f f' : Fit F w) : f.a = f'.a := by
  by_contra h
  exact absurd (f'.minimum _ f.feasible) (not_le.mpr (f.lt_of_ne f'.feasible (Ne.symm h)))

instance : Subsingleton (Fit F w) := ⟨fun f f' => by
  have := unique f f'
  cases f; cases f'; simp_all⟩

/-- The converse. A positive feasible point satisfying the first-order equations is the fit. -/
def ofStationary {a : Fin m → ℝ} (ha : A.realFeasible b a) (hp : ∀ i ∈ F.I, 0 < a i)
    (h : ∀ c : Fin m → ℝ, (A.A.map Int.cast) *ᵥ c = 0 → (∀ i ∉ F.I, c i = 0) →
      ∑ i ∈ F.I, c i * Real.log (a i / w.val i) = 0) : Fit F w where
  a := a
  feasible := ha
  minimum x hx := by
    rw [gap_of_stationary ha hx hp h]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i hi => Fit.excess_nonneg (hp i hi) (hx.1 i))

/-! ## Degenerate faces -/

/-- With empty support the total is zero, the fit is the origin and the objective vanishes. -/
theorem empty (h : F.I = ∅) : f.a = 0 ∧ A.N b = 0 ∧ ∀ x, phi F w x = 0 :=
  ⟨funext fun i => f.zero_off (by simp [h]),
    (Model.active_empty_iff F.inhabited).mp (Model.face_unique F ▸ h), fun x => by simp [phi, h]⟩

/-- In dimension zero the fit is the only real solution, hence every integer solution. -/
theorem dim_zero (h : F.dim = 0) {y : Point m} (hy : y ∈ A.fiber b) (i : Fin m) :
    (y i : ℝ) = f.a i :=
  congrFun (F.unique_of_dim_zero h (Model.real_of_mem hy) f.feasible) i

end Fit
end EntropyFiber
