module
public import EntropyFiber.Fan
public import EntropyFiber.Ray
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
namespace EntropyFiber
noncomputable section
variable {s m : ℕ}

/-! ## Combining two moves without cancellation -/

theorem factorial_spread (c u v : ℕ) :
    (c + u).factorial * (c + v).factorial ≤ c.factorial * (c + u + v).factorial := by
  induction v with
  | zero => simp [mul_comm]
  | succ v ih =>
    rw [← add_assoc, ← add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    calc (c + u).factorial * ((c + v + 1) * (c + v).factorial)
        = (c + v + 1) * ((c + u).factorial * (c + v).factorial) := by ring
      _ ≤ (c + u + v + 1) * (c.factorial * (c + u + v).factorial) := by gcongr; omega
      _ = _ := by ring

/-- One cell, with p and p' between a and t. -/
theorem weight_spread {w : ℝ} (hw : 0 < w) {a t p p' : ℕ} (hs : p + p' = a + t)
    (h : a ≤ p ∧ a ≤ p' ∨ p ≤ a ∧ p' ≤ a) :
    w ^ t / t.factorial * (w ^ a / a.factorial) ≤
      w ^ p / p.factorial * (w ^ p' / p'.factorial) := by
  have hf : p.factorial * p'.factorial ≤ t.factorial * a.factorial := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h₂
      obtain rfl : t = a + u + v := by omega
      rw [mul_comm (Nat.factorial (a + u + v))]
      exact factorial_spread a u v
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show t ≤ p by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show t ≤ p' by omega)
      obtain rfl : a = t + u + v := by omega
      rw [hu, hv]
      exact factorial_spread t u v
  have hf' : (p.factorial : ℝ) * p'.factorial ≤ t.factorial * a.factorial := by exact_mod_cast hf
  have h₁ : (0 : ℝ) < p.factorial * p'.factorial := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, show t + a = p + p' by omega]
  exact div_le_div_of_nonneg_left (by positivity) h₁ hf'

theorem ratio_nonneg (w : Weights m) (y : Point m) (x : Move m) : 0 ≤ ratio w y x := by
  unfold ratio
  split
  · exact (div_pos (q_pos _ _) (q_pos _ _)).le
  · exact le_rfl

theorem ratio_pos_iff {w : Weights m} {y : Point m} {x : Move m} :
    0 < ratio w y x ↔ ∀ h, 0 ≤ x h := by
  unfold ratio
  split
  · next h => exact ⟨fun _ => h, fun _ => div_pos (q_pos _ _) (q_pos _ _)⟩
  · next h => exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' h⟩

/-- Two moves with the same sign in every cell lose at least the product of their masses. -/
theorem ratio_add_le (w : Weights m) (y : Point m) {u v : Move m} (hc : ∀ h, 0 ≤ u h * v h) :
    ratio w y (fun h => y h + (u h + v h)) ≤
      ratio w y (fun h => y h + u h) * ratio w y (fun h => y h + v h) := by
  by_cases ho : ∀ h, 0 ≤ (y h : ℤ) + (u h + v h)
  swap
  · rw [ratio, ite_eq_right ho]
    exact mul_nonneg (ratio_nonneg ..) (ratio_nonneg ..)
  have sign : ∀ h, 0 ≤ u h ∧ 0 ≤ v h ∨ u h ≤ 0 ∧ v h ≤ 0 := fun h => mul_nonneg_iff.mp (hc h)
  have hu : ∀ h, 0 ≤ (y h : ℤ) + u h := fun h => by have := ho h; have := sign h; omega
  have hv : ∀ h, 0 ≤ (y h : ℤ) + v h := fun h => by have := ho h; have := sign h; omega
  have hq := q_pos w y
  rw [ratio, ratio, ratio, ite_eq_left ho, ite_eq_left hu, ite_eq_left hv, div_mul_div_comm,
    div_le_div_iff₀ hq (mul_pos hq hq), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hq.le
  simp only [q, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun h _ => ?_) fun h _ => ?_
  · have := w.property h
    positivity
  · refine weight_spread (w.property h) ?_ ?_ <;>
      (have := ho h; have := hu h; have := hv h; have := sign h; omega)

namespace Fan
variable {A : Model s m} {b : RHS s} {F : Face A b} (G : Fan F) (w : Weights m) (y : Point m)

/-- Relative mass R(U_j k). -/
def rel (j : Fin G.count) (k : Point F.dim) : ℝ := ratio w y (shifted (G := G) y j k)

theorem displacement_add (j : Fin G.count) (k l : Point F.dim) (h : Fin m) :
    G.displacement j (k + l) h = G.displacement j k h + G.displacement j l h := by
  simp [displacement, add_mul, Finset.sum_add_distrib]

theorem displacement_kernel (j : Fin G.count) (k : Point F.dim) : F.kernel (G.displacement j k) := by
  constructor
  · have : G.displacement j k = ∑ t, (k t : ℤ) • G.ray j t := by
      ext h; simp [displacement]
    rw [this, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [Matrix.mulVec_smul, (G.kernel j t).1, smul_zero]
  · intro h hh
    exact Finset.sum_eq_zero fun t _ => by rw [(G.kernel j t).2 h hh, mul_zero]

theorem displacement_conformal (j : Fin G.count) (k l : Point F.dim) (h : Fin m) :
    0 ≤ G.displacement j k h * G.displacement j l h := by
  simp only [displacement, Finset.sum_mul_sum]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => ?_
  have := G.compatible j a c h
  rw [mul_mul_mul_comm]
  positivity

theorem displacement_injective (j : Fin G.count) : Function.Injective (G.displacement j) := by
  intro k l h
  obtain ⟨z, _, hz⟩ := G.basis j _ (G.displacement_kernel j k)
  have h₁ := hz (fun i => (k i : ℤ)) fun _ => rfl
  have h₂ := hz (fun i => (l i : ℤ)) fun i => congrFun h i
  funext i
  exact_mod_cast congrFun (h₁.trans h₂.symm) i

variable {w y}

theorem rel_nonneg (j : Fin G.count) (k : Point F.dim) : 0 ≤ G.rel w y j k := ratio_nonneg ..

theorem rel_pos_iff {j : Fin G.count} {k : Point F.dim} :
    0 < G.rel w y j k ↔ ∀ h, 0 ≤ shifted (G := G) y j k h := ratio_pos_iff

theorem rel_zero (j : Fin G.count) : G.rel w y j 0 = 1 := by
  have : shifted (G := G) y j 0 = fun h => (y h : ℤ) := by ext h; simp [shifted]
  rw [rel, this, ratio, ite_eq_left (fun h => Int.natCast_nonneg _)]
  simp only [Int.toNat_natCast]
  exact div_self (q_pos w y).ne'

/-- Submultiplicativity inside one cone. -/
theorem rel_add_le (j : Fin G.count) (k l : Point F.dim) :
    G.rel w y j (k + l) ≤ G.rel w y j k * G.rel w y j l := by
  have := ratio_add_le w y (G.displacement_conformal j k l)
  simp only [← displacement_add] at this
  exact this

/-- The first inequality of (11.4). -/
theorem rel_le_prod (j : Fin G.count) (k : Point F.dim) :
    G.rel w y j k ≤ ∏ i, G.rel w y j (Pi.single i (k i)) := by
  have (S : Finset (Fin F.dim)) :
      G.rel w y j (∑ i ∈ S, Pi.single i (k i)) ≤ ∏ i ∈ S, G.rel w y j (Pi.single i (k i)) := by
    induction S using Finset.induction_on with
    | empty => simp [rel_zero]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (G.rel_add_le j _ _).trans (mul_le_mul_of_nonneg_left ih (G.rel_nonneg j _))
  simpa only [Finset.univ_sum_single] using this Finset.univ

end Fan

/-! ## Points of the fiber around a mode -/

section Fiber
variable {A : Model s m} {b : RHS s} {F : Face A b} {w : Weights m} {y : Point m}

theorem shift_mem {g : Move m} (hy : y ∈ A.fiber b) (hg : F.kernel g)
    (ho : ∀ h, 0 ≤ (y h : ℤ) + g h) : (fun h => ((y h : ℤ) + g h).toNat) ∈ A.fiber b := by
  rw [Model.mem_fiber, Model.feasible]
  have he : (fun h => (((y h : ℤ) + g h).toNat : ℤ)) = (fun h => (y h : ℤ)) + g :=
    funext fun h => Int.toNat_of_nonneg (ho h)
  rw [he, Matrix.mulVec_add, hg.1, add_zero]
  exact (A.mem_fiber b).mp hy

theorem zero_outside (F : Face A b) {x : Point m} (hx : x ∈ A.fiber b) {h : Fin m} (hh : h ∉ F.I) :
    x h = 0 := by
  by_contra hn
  refine hh ((F.active h).mpr ⟨fun i => x i, ⟨fun i => Nat.cast_nonneg _, ?_⟩,
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)⟩)
  funext i
  have := congrFun ((A.mem_fiber b).mp hx) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
  exact_mod_cast this

theorem difference_kernel (F : Face A b) {x : Point m} (hx : x ∈ A.fiber b) (hy : y ∈ A.fiber b) :
    F.kernel (fun h => (x h : ℤ) - y h) := by
  constructor
  · have : (fun h => (x h : ℤ) - y h) = (fun h => (x h : ℤ)) - fun h => (y h : ℤ) := rfl
    rw [this, Matrix.mulVec_sub, (A.mem_fiber b).mp hx, (A.mem_fiber b).mp hy, sub_self]
  · intro h hh
    simp only [zero_outside F hx hh, zero_outside F hy hh, sub_self]

theorem ratio_le_one {g : Move m} (hy : IsMode A w b y) (hg : F.kernel g) :
    ratio w y (fun h => y h + g h) ≤ 1 := by
  unfold ratio
  split
  · next ho => exact (div_le_one (q_pos w y)).mpr (hy.2 _ (shift_mem hy.1 hg ho))
  · exact zero_le_one

namespace Fan
variable (G : Fan F)

theorem rel_le_one (hy : IsMode A w b y) (j : Fin G.count) (k : Point F.dim) :
    G.rel w y j k ≤ 1 := ratio_le_one hy (G.displacement_kernel j k)

/-- Lemma 12.2 for arbitrary increments. -/
theorem rel_antitone (hy : IsMode A w b y) (j : Fin G.count) : Antitone (G.rel w y j) := by
  intro k l hkl
  have h := G.rel_add_le (w := w) (y := y) j k (fun i => l i - k i)
  rw [show k + (fun i => l i - k i) = l from funext fun i => Nat.add_sub_cancel' (hkl i)] at h
  exact h.trans (mul_le_of_le_one_right (G.rel_nonneg j k) (G.rel_le_one hy j _))

end Fan

/-- The total relative mass Z. -/
def relMass (A : Model s m) (w : Weights m) (b : RHS s) (y : Point m) : ℝ :=
  ∑ x ∈ A.fiber b, q w x / q w y

theorem relMass_eq : relMass A w b y = A.mass w b / q w y := (Finset.sum_div ..).symm

theorem one_le_relMass (hy : y ∈ A.fiber b) : 1 ≤ relMass A w b y := by
  rw [relMass, ← div_self (q_pos w y).ne']
  exact Finset.single_le_sum (f := fun x => q w x / q w y)
    (fun x _ => (div_pos (q_pos w x) (q_pos w y)).le) hy

theorem ratio_of_mem (x : Point m) : ratio w y (fun h => (x h : ℤ)) = q w x / q w y := by
  rw [ratio, ite_eq_left (fun h => Int.natCast_nonneg _)]
  simp only [Int.toNat_natCast]

end Fiber

/-! ## Block heights and their total mass -/

namespace Widths
variable {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} (W : Widths G)

theorem n_pos (j : Fin G.count) (i : Fin F.dim) : 0 < W.n j i := Nat.two_pow_pos _

/-- V_j. -/
def volume (j : Fin G.count) : ℕ := ∏ i, W.n j i

/-- W = 2^d ∑ V_j. -/
def total : ℕ := 2 ^ F.dim * ∑ j, W.volume j

/-- K, the sum of the block indices. -/
def block (j : Fin G.count) (k : Point F.dim) : ℕ := ∑ i, k i / W.n j i

theorem volume_pos (j : Fin G.count) : 0 < W.volume j := Finset.prod_pos fun i _ => W.n_pos j i

theorem corner_block (c : Corner W) : c.K = W.block c.j c.k := rfl

end Widths

theorem hasSum_block (n : ℕ) (hn : 0 < n) :
    HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k / n)) (2 * n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h₁ : HasSum (fun _ : Fin n => (1 : ℝ)) n := by simpa using hasSum_fintype fun _ : Fin n => (1 : ℝ)
  have h := hasSum_geometric_two.mul h₁ (hasSum_geometric_two.summable.mul_of_nonneg h₁.summable
    (fun _ => by positivity) (fun _ => zero_le_one))
  refine ((Nat.divModEquiv n).hasSum_iff.mpr h).congr_fun fun k => ?_
  simp [Nat.divModEquiv]

theorem hasSum_pi : ∀ {d : ℕ} {f : Fin d → ℕ → ℝ} {a : Fin d → ℝ}, (∀ i k, 0 ≤ f i k) →
    (∀ i, HasSum (f i) (a i)) → HasSum (fun k : Fin d → ℕ => ∏ i, f i (k i)) (∏ i, a i)
  | 0, _, _, _, _ => by simp
  | d + 1, f, a, h₀, h => by
    have ih := hasSum_pi (fun i k => h₀ i.succ k) fun i => h i.succ
    have := (h 0).mul ih ((h 0).summable.mul_of_nonneg ih.summable (h₀ 0)
      fun k => Finset.prod_nonneg fun i _ => h₀ _ _)
    rw [Fin.prod_univ_succ]
    refine (Fin.consEquiv fun _ : Fin (d + 1) => ℕ).hasSum_iff.mp (this.congr_fun fun k => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- One cone of the envelope has mass 2^d V_j. -/
theorem Widths.hasSum_envelope {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (W : Widths G) (j : Fin G.count) :
    HasSum (fun k : Point F.dim => (1 / 2 : ℝ) ^ W.block j k) (2 ^ F.dim * W.volume j) := by
  have := hasSum_pi (f := fun i k => (1 / 2 : ℝ) ^ (k / W.n j i)) (fun _ _ => by positivity)
    fun i => hasSum_block _ (W.n_pos j i)
  simpa [Finset.prod_pow_eq_pow_sum, Widths.block, Widths.volume, Finset.prod_mul_distrib] using this

/-! ## Integer points of a simplex -/

open Ray in
/-- A supporting line of the cell loss at an integer. -/
theorem cell_tangent (w : ℝ) (a b : ℕ) :
    cell w a + (Real.log (a + 1) - Real.log w) * ((b : ℝ) - a) ≤ cell w b := by
  rcases le_total a b with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have : ∑ _l ∈ Finset.range t, (Real.log ((a : ℝ) + 1) - Real.log w) ≤ cell w (a + t) - cell w a := by
      rw [cell_add]
      refine Finset.sum_le_sum fun l _ => sub_le_sub_right (Real.log_le_log (by positivity) ?_) _
      linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have : cell w (b + t) - cell w b ≤
        ∑ _l ∈ Finset.range t, (Real.log (((b + t : ℕ) : ℝ) + 1) - Real.log w) := by
      rw [cell_add]
      refine Finset.sum_le_sum fun l hl => sub_le_sub_right (Real.log_le_log (by positivity) ?_) _
      have : (l : ℝ) ≤ t := by exact_mod_cast (Finset.mem_range.mp hl).le
      push_cast
      linarith
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this ⊢
    linarith

open Ray in
theorem half_le_ratio_iff {w : Weights m} {y : Point m} {x : Move m} : 1 / 2 ≤ ratio w y x ↔
    (∀ h, 0 ≤ x h) ∧ ∑ h, (cell (w.val h) (x h).toNat - cell (w.val h) (y h)) ≤ Real.log 2 := by
  by_cases ho : ∀ h, 0 ≤ x h
  swap
  · rw [ratio, ite_eq_right ho]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h.1 ho⟩
  have hq := q_pos w (fun h => (x h).toNat)
  rw [ratio, ite_eq_left ho, ← Real.log_le_log_iff (by norm_num) (div_pos hq (q_pos w y)),
    Real.log_div hq.ne' (q_pos w y).ne', log_q, log_q, one_div, Real.log_inv,
    Finset.sum_sub_distrib]
  constructor
  · intro h; exact ⟨ho, by linarith⟩
  · rintro ⟨-, h⟩; linarith

namespace Fan
variable {A : Model s m} {b : RHS s} {F : Face A b} (G : Fan F) {w : Weights m} {y : Point m}

open Ray in
/-- Section 11.11: relative mass at least 1/2 at the vertices y and y + l_i g_i passes to every
integer point of their convex hull. -/
theorem simplex {j : Fin G.count} {l k : Point F.dim} (c : Fin F.dim → ℝ) (c0 : ∀ i, 0 ≤ c i)
    (c1 : ∑ i, c i ≤ 1) (hc : ∀ i, (k i : ℝ) = c i * l i)
    (hl : ∀ i, 1 / 2 ≤ G.rel w y j (Pi.single i (l i))) : 1 / 2 ≤ G.rel w y j k := by
  simp only [rel, half_le_ratio_iff] at hl ⊢
  let v : Fin F.dim → Fin m → ℕ := fun i h => (shifted (G := G) y j (Pi.single i (l i)) h).toNat
  have hv : ∀ i h, (v i h : ℝ) = y h + l i * G.ray j i h := by
    intro i h
    have : ((v i h : ℕ) : ℤ) = y h + l i * G.ray j i h := by
      rw [Int.toNat_of_nonneg ((hl i).1 h)]
      simp [shifted, Pi.single_apply]
    exact_mod_cast this
  have hx : ∀ h, ((shifted (G := G) y j k h : ℤ) : ℝ) =
      (1 - ∑ i, c i) * y h + ∑ i, c i * v i h := by
    intro h
    simp only [hv, shifted, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    simp only [hc, mul_assoc]
    ring
  have h0 : ∀ h, 0 ≤ shifted (G := G) y j k h := by
    intro h
    have : (0 : ℝ) ≤ (shifted (G := G) y j k h : ℤ) := by
      rw [hx]
      exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (c0 i) (Nat.cast_nonneg _))
    exact_mod_cast this
  refine ⟨h0, ?_⟩
  have cellwise : ∀ h, cell (w.val h) (shifted (G := G) y j k h).toNat - cell (w.val h) (y h) ≤
      ∑ i, c i * (cell (w.val h) (v i h) - cell (w.val h) (y h)) := by
    intro h
    set X := (shifted (G := G) y j k h).toNat with hX
    have hX' : (X : ℝ) = (1 - ∑ i, c i) * y h + ∑ i, c i * v i h := by
      rw [← hx h, hX]
      exact_mod_cast Int.toNat_of_nonneg (h0 h)
    set t := Real.log ((X : ℝ) + 1) - Real.log (w.val h)
    have h₁ := mul_le_mul_of_nonneg_left (cell_tangent (w.val h) X (y h))
      (show 0 ≤ 1 - ∑ i, c i by linarith)
    have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (cell_tangent (w.val h) X (v i h)) (c0 i)
    have e : ∑ i, c i * (cell (w.val h) X + t * ((v i h : ℝ) - X)) =
        (∑ i, c i) * (cell (w.val h) X - t * X) + t * ∑ i, c i * v i h := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e' : ∑ i, c i * (cell (w.val h) (v i h) - cell (w.val h) (y h)) =
        ∑ i, c i * cell (w.val h) (v i h) - (∑ i, c i) * cell (w.val h) (y h) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h₂
    rw [e']
    have : t * (X : ℝ) = t * ((1 - ∑ i, c i) * y h) + t * ∑ i, c i * v i h := by rw [hX']; ring
    linarith
  calc _ ≤ ∑ h, ∑ i, c i * (cell (w.val h) (v i h) - cell (w.val h) (y h)) :=
        Finset.sum_le_sum fun h _ => cellwise h
    _ = ∑ i, c i * ∑ h, (cell (w.val h) (v i h) - cell (w.val h) (y h)) := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, c i * Real.log 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i).2 (c0 i)
    _ ≤ Real.log 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) c1

/-- The box 0 ≤ k_i ≤ ⌊l_i / d⌋ lies in the simplex. An axis with l_i = 0 keeps its one point. -/
theorem box {j : Fin G.count} {l k : Point F.dim} (hk : ∀ i, k i ≤ l i / F.dim)
    (hl : ∀ i, 1 / 2 ≤ G.rel w y j (Pi.single i (l i))) : 1 / 2 ≤ G.rel w y j k := by
  have le (i) : (k i : ℝ) ≤ l i / F.dim := (Nat.cast_le.mpr (hk i)).trans Nat.cast_div_le
  refine G.simplex (fun i => (k i : ℝ) / l i) (fun i => by positivity) ?_ (fun i => ?_) hl
  · calc ∑ i, (k i : ℝ) / l i ≤ ∑ _i : Fin F.dim, 1 / (F.dim : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (l i).eq_zero_or_pos with h | h
          · simp [h]
          · have hl' : (0 : ℝ) < l i := by exact_mod_cast h
            rw [div_le_iff₀ hl', one_div_mul_eq_div]
            exact le i
      _ ≤ 1 := by simpa using mul_inv_le_one
  · rcases (l i).eq_zero_or_pos with h | h
    · have := hk i
      rw [h, Nat.zero_div, Nat.le_zero] at this
      simp [this]
    · have hl' : (l i : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp

end Fan

/-! ## Bounds for Z, V_j and W -/

/-- d D₀ / η, the loss per axis. -/
def axisLoss (m d g : ℕ) : ℝ := d * 2 ^ Ray.multExp g / Ray.eta m g

/-- C₁ = 2 (d D₀ / η)^d. -/
def coneLoss (m d g : ℕ) : ℝ := 2 * axisLoss m d g ^ d

theorem coneLoss_nonneg (m d g : ℕ) : 0 ≤ coneLoss m d g := by
  unfold coneLoss axisLoss Ray.eta; positivity

section Bounds
variable {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} {w : Weights m} {y : Point m}

/-- The block heights dominate the relative mass in every label. -/
def Widths.Dominates (W : Widths G) (w : Weights m) (y : Point m) : Prop :=
  ∀ j k, G.rel w y j k ≤ (1 / 2) ^ W.block j k

/-- (11.4) with the widths of Proposition 11.1. -/
theorem widths_dominate {g : ℕ} (hG : ∀ j i h, (G.ray j i h).natAbs ≤ g) (hy : IsMode A w b y) :
    (Ray.widths G w y g).Dominates w y := by
  intro j k
  refine (G.rel_le_prod j k).trans ?_
  rw [Widths.block, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => G.rel_nonneg _ _)
    fun i _ => (Ray.axis G hG hy j i).1 (k i)

/-- The rescaled mass used by the corner routine lies in [0,1]. -/
theorem Widths.Dominates.scaled {W : Widths G} (h : W.Dominates w y) (j : Fin G.count)
    (k : Point F.dim) : 0 ≤ 2 ^ W.block j k * G.rel w y j k ∧ 2 ^ W.block j k * G.rel w y j k ≤ 1 := by
  refine ⟨mul_nonneg (by positivity) (G.rel_nonneg _ _), ?_⟩
  calc _ ≤ (2 : ℝ) ^ W.block j k * (1 / 2) ^ W.block j k :=
        mul_le_mul_of_nonneg_left (h j k) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The target is covered with at least one label at each point. -/
theorem Widths.Dominates.relMass_le {W : Widths G} (h : W.Dominates w y) (hy : y ∈ A.fiber b) :
    relMass A w b y ≤ W.total := by
  classical
  have cover : ∀ x : Point m, ∃ p : Fin G.count × Point F.dim, x ∈ A.fiber b →
      ∀ i, (x i : ℤ) = shifted (G := G) y p.1 p.2 i := by
    intro x
    by_cases hx : x ∈ A.fiber b
    · obtain ⟨j, k, hk⟩ := G.cover _ (difference_kernel F hx hy)
      exact ⟨(j, k), fun _ i => by have := hk i; simp only [shifted]; omega⟩
    · obtain ⟨j, _⟩ := G.cover 0 ⟨Matrix.mulVec_zero _, fun _ _ => rfl⟩
      exact ⟨(j, 0), fun h => absurd h hx⟩
  choose p hp using cover
  calc relMass A w b y = ∑ x ∈ A.fiber b, G.rel w y (p x).1 (p x).2 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← ratio_of_mem, Fan.rel]
        exact congrArg _ (funext (hp x hx))
    _ ≤ ∑ x ∈ A.fiber b, (1 / 2 : ℝ) ^ W.block (p x).1 (p x).2 := Finset.sum_le_sum fun x _ => h _ _
    _ = ∑ j, ∑ x ∈ (A.fiber b).filter (fun x => (p x).1 = j), (1 / 2 : ℝ) ^ W.block (p x).1 (p x).2 :=
        (Finset.sum_fiberwise _ _ _).symm
    _ ≤ ∑ j, 2 ^ F.dim * (W.volume j : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have inj : Set.InjOn (fun x => (p x).2) ((A.fiber b).filter (fun x => (p x).1 = j)) := by
          intro x hx x' hx' e
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hx'
          have e' : p x = p x' := Prod.ext (hx.2.trans hx'.2.symm) e
          funext i
          have h₁ := hp x hx.1 i
          rw [e', ← hp x' hx'.1 i] at h₁
          exact_mod_cast h₁
        rw [Finset.sum_congr rfl (g := fun x => (1 / 2 : ℝ) ^ W.block j (p x).2)
          (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          ← Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ W.block j k) inj]
        exact sum_le_hasSum _ (fun _ _ => by positivity) (W.hasSum_envelope j)
    _ = W.total := by rw [← Finset.mul_sum]; simp [Widths.total]

theorem box_card_le (hy : y ∈ A.fiber b) (j : Fin G.count) {l : Point F.dim}
    (hl : ∀ i, 1 / 2 ≤ G.rel w y j (Pi.single i (l i))) :
    ((∏ i, (l i / F.dim + 1) : ℕ) : ℝ) ≤ 2 * relMass A w b y := by
  classical
  let B : Finset (Point F.dim) := Fintype.piFinset fun i => Finset.range (l i / F.dim + 1)
  let x : Point F.dim → Point m := fun k h => (shifted (G := G) y j k h).toNat
  have half : ∀ k ∈ B, 1 / 2 ≤ G.rel w y j k := fun k hk =>
    G.box (fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i))) hl
  have ho : ∀ k ∈ B, ∀ h, 0 ≤ shifted (G := G) y j k h := fun k hk =>
    G.rel_pos_iff.mp (lt_of_lt_of_le (by norm_num) (half k hk))
  have inj : Set.InjOn x B := by
    intro k hk k' hk' e
    refine G.displacement_injective j (funext fun h => ?_)
    have h₁ : ((x k h : ℕ) : ℤ) = x k' h := by rw [e]
    simp only [x] at h₁
    rw [Int.toNat_of_nonneg (ho k hk h), Int.toNat_of_nonneg (ho k' hk' h)] at h₁
    exact add_left_cancel h₁
  have h₁ : (B.card : ℝ) * (1 / 2) ≤ relMass A w b y := by
    calc (B.card : ℝ) * (1 / 2) = ∑ _k ∈ B, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ B, G.rel w y j k := Finset.sum_le_sum half
      _ = ∑ k ∈ B, q w (x k) / q w y := Finset.sum_congr rfl fun k hk => by
          rw [Fan.rel, ratio, ite_eq_left (ho k hk)]
      _ = ∑ z ∈ B.image x, q w z / q w y := (Finset.sum_image (f := fun z => q w z / q w y) inj).symm
      _ ≤ relMass A w b y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun z _ _ => (div_pos (q_pos w z) (q_pos w y)).le
          intro z hz
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
          exact shift_mem hy (G.displacement_kernel j k) (ho k hk)
  have h₂ : B.card = ∏ i, (l i / F.dim + 1) := by simp [B, Fintype.card_piFinset]
  rw [← h₂]
  linarith

/-- (11.5): V_j ≤ C₁ Z for each cone separately. -/
theorem volume_le {g : ℕ} (hG : ∀ j i h, (G.ray j i h).natAbs ≤ g) (hy : IsMode A w b y)
    (j : Fin G.count) :
    ((Ray.widths G w y g).volume j : ℝ) ≤ coneLoss m F.dim g * relMass A w b y := by
  let l : Point F.dim := fun i => Ray.initial w y (G.ray j i) g
  have hbox := box_card_le hy.1 j (l := l) fun i => (Ray.axis G hG hy j i).2.1 _ le_rfl
  have side : ∀ i, ((Ray.widths G w y g).n j i : ℝ) ≤
      axisLoss m F.dim g * ((l i / F.dim + 1 : ℕ) : ℝ) := by
    intro i
    obtain ⟨h, hh⟩ := Function.ne_iff.mp (Ray.ray_ne_zero G j i)
    have hh' : G.ray j i h ≠ 0 := hh
    have hg : 0 < g := by have := hG j i h; omega
    have hm : 0 < m := h.pos
    have hd : 0 < F.dim := i.pos
    have he : 0 < Ray.eta m g := by unfold Ray.eta; positivity
    have h₁ := (Ray.axis G hG hy j i).2.2.1
    have h₂ : (l i : ℝ) + 1 ≤ F.dim * ((l i / F.dim + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (l i) hd
    have h₃ := h₁.trans h₂
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h₃
    rw [axisLoss, div_mul_eq_mul_div, le_div_iff₀ he]
    linarith
  calc ((Ray.widths G w y g).volume j : ℝ) = ∏ i, ((Ray.widths G w y g).n j i : ℝ) := by
        simp [Widths.volume]
    _ ≤ ∏ i, (axisLoss m F.dim g * ((l i / F.dim + 1 : ℕ) : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => side i
    _ = axisLoss m F.dim g ^ F.dim * ((∏ i, (l i / F.dim + 1) : ℕ) : ℝ) := by
        rw [Finset.prod_mul_distrib]; simp
    _ ≤ axisLoss m F.dim g ^ F.dim * (2 * relMass A w b y) :=
        mul_le_mul_of_nonneg_left hbox (by unfold axisLoss Ray.eta; positivity)
    _ = _ := by unfold coneLoss; ring

/-- No outcome is more likely than the mode, so H ≥ log₂ Z. -/
theorem logb_relMass_le_entropy (hy : IsMode A w b y) (hne : (A.fiber b).Nonempty) :
    Real.logb 2 (relMass A w b y) ≤ A.entropy w b hne := by
  have hZ : 0 < relMass A w b y := lt_of_lt_of_le one_pos (one_le_relMass hy.1)
  calc Real.logb 2 (relMass A w b y)
      = ∑ x ∈ A.fiber b, A.prob w b hne x * Real.logb 2 (relMass A w b y) := by
        rw [← Finset.sum_mul, A.sum_prob, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hp := A.prob_pos w b hne hx
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        refine Real.logb_le_logb_of_le one_lt_two hZ ?_
        rw [le_div_iff₀ hp, relMass_eq, Model.prob, ite_eq_left hx,
          div_mul_div_cancel₀' (A.mass_pos w b hne).ne']
        exact (div_le_one (q_pos w y)).mpr (hy.2 x hx)

/-- (11.6), for any bound of the form V ≤ C Z. -/
theorem logb_le_entropy {V : ℕ} {C : ℝ} (hV : 0 < V) (hy : IsMode A w b y)
    (h : (V : ℝ) ≤ C * relMass A w b y) (hne : (A.fiber b).Nonempty) :
    Real.logb 2 V ≤ A.entropy w b hne + Real.logb 2 C := by
  have hZ : 0 < relMass A w b y := lt_of_lt_of_le one_pos (one_le_relMass hy.1)
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have hC : 0 < C := pos_of_mul_pos_left (hV'.trans_le h) hZ.le
  have h₁ := Real.logb_le_logb_of_le one_lt_two hV' h
  rw [Real.logb_mul hC.ne' hZ.ne'] at h₁
  linarith [logb_relMass_le_entropy hy hne]

/-- Section 11.13 for one fan. -/
theorem envelope {g : ℕ} (hG : ∀ j i h, (G.ray j i h).natAbs ≤ g) (hy : IsMode A w b y) :
    let W := Ray.widths G w y g
    let Z := relMass A w b y
    let C₁ := coneLoss m F.dim g
    (∀ j, (W.volume j : ℝ) ≤ C₁ * Z) ∧ Z ≤ W.total ∧
    (W.total : ℝ) ≤ 2 ^ F.dim * G.count * C₁ * Z ∧
    ∀ (hne : (A.fiber b).Nonempty) (j), Real.logb 2 (W.volume j) ≤ A.entropy w b hne + Real.logb 2 C₁ := by
  intro W Z C₁
  have hV := volume_le (w := w) hG hy
  refine ⟨hV, (widths_dominate hG hy).relMass_le hy.1, ?_, fun hne j =>
    logb_le_entropy (W.volume_pos j) hy (hV j) hne⟩
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hV j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  calc (W.total : ℝ) = 2 ^ F.dim * ∑ j, (W.volume j : ℝ) := by simp [Widths.total]
    _ ≤ 2 ^ F.dim * (G.count * (C₁ * Z)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end Bounds

/-! ## Constants uniform in the right-hand side -/

section Uniform
variable {A : Model s m} {b b' : RHS s}

/-- A fan depends on the face only through its support. -/
def Fan.transport {F : Face A b} (G : Fan F) (F' : Face A b') (h : F.I = F'.I) : Fan F' := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain rfl : I = I' := h
  exact ⟨G.count, G.ray, G.kernel, G.compatible, G.basis, G.cover⟩

theorem Fan.transport_spec {F : Face A b} (G : Fan F) (F' : Face A b') (h : F.I = F'.I) :
    (G.PatternRule → (G.transport F' h).PatternRule) ∧ (G.transport F' h).count = G.count ∧
    ∀ g : ℕ, (∀ j i t, (G.ray j i t).natAbs ≤ g) →
      ∀ j i t, ((G.transport F' h).ray j i t).natAbs ≤ g := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain rfl : I = I' := h
  exact ⟨fun h => h, rfl, fun g h => h⟩

theorem Fan.transport_trans {b'' : RHS s} {F : Face A b} (G : Fan F) (F' : Face A b')
    (F'' : Face A b'') (h : F.I = F'.I) (h' : F'.I = F''.I) :
    (G.transport F' h).transport F'' h' = G.transport F'' (h.trans h') := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain ⟨I'', e'', a''⟩ := F''
  obtain rfl : I = I' := h
  obtain rfl : I = I'' := h'
  rfl

/-- One fan for each support, hence finitely many fans for the fixed model. -/
structure FanFamily (A : Model s m) where
  fan : ∀ {b : RHS s} (F : Face A b), Fan F
  pattern : ∀ {b : RHS s} (F : Face A b), (fan F).PatternRule
  same : ∀ {b b' : RHS s} (F : Face A b) (F' : Face A b') (h : F.I = F'.I),
    fan F' = (fan F).transport F' h
  /-- G, at least every generator entry. -/
  entry : ℕ
  entry_le : ∀ {b : RHS s} (F : Face A b) (j i h), ((fan F).ray j i h).natAbs ≤ entry
  /-- J, at least every number of labels. -/
  labels : ℕ
  labels_le : ∀ {b : RHS s} (F : Face A b), (fan F).count ≤ labels

theorem fanFamily_exists (A : Model s m) : Nonempty (FanFamily A) := by
  classical
  let Occurs (I : Finset (Fin m)) : Prop := ∃ p : Σ b, Face A b, p.2.I = I
  let base (I) (h : Occurs I) : Fan h.choose.2 := (fan_exists h.choose.2).choose
  have base_pattern (I) (h : Occurs I) : (base I h).PatternRule := (fan_exists h.choose.2).choose_spec
  let occ {b : RHS s} (F : Face A b) : Occurs F.I := ⟨⟨b, F⟩, rfl⟩
  let entry (I) : ℕ := if h : Occurs I then Ray.bound (base I h) else 0
  let labels (I) : ℕ := if h : Occurs I then (base I h).count else 0
  have entry_eq (I) (h : Occurs I) : entry I = Ray.bound (base I h) := dite_eq_left h
  have labels_eq (I) (h : Occurs I) : labels I = (base I h).count := dite_eq_left h
  refine ⟨⟨fun {b} F => (base F.I (occ F)).transport F (occ F).choose_spec,
    fun F => ((base F.I (occ F)).transport_spec F _).1 (base_pattern _ _), ?_,
    Finset.univ.sup entry, fun F => ((base F.I (occ F)).transport_spec F _).2.2 _ fun j i h => ?_,
    Finset.univ.sup labels, fun F => ?_⟩⟩
  · intro b b' F F' h
    rw [Fan.transport_trans]
    have move : ∀ {I I'} (_ : I = I') (o : Occurs I) (o' : Occurs I')
        (e : o.choose.2.I = F'.I) (e' : o'.choose.2.I = F'.I),
        (base I' o').transport F' e' = (base I o).transport F' e := by
      rintro I _ rfl o o' e e'
      rfl
    exact move h _ _ _ _
  · refine (Ray.le_bound _ j i h).trans ?_
    rw [← entry_eq]
    exact Finset.le_sup (f := entry) (Finset.mem_univ _)
  · rw [((base F.I (occ F)).transport_spec F _).2.1, ← labels_eq]
    exact Finset.le_sup (f := labels) (Finset.mem_univ _)

theorem Face.dim_le (F : Face A b) : F.dim ≤ m :=
  (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans (Fintype.card_fin m).le)

namespace FanFamily
variable (T : FanFamily A)

def widths (w : Weights m) (F : Face A b) (y : Point m) : Widths (T.fan F) :=
  Ray.widths (T.fan F) w y T.entry

/-- C₁ over all faces. -/
def cone : ℝ := ∑ d ∈ Finset.range (m + 1), coneLoss m d T.entry

/-- C = 2^d J C₁ over all faces. -/
def loss : ℝ := 2 ^ m * T.labels * T.cone

/-- Chapter 11 with C₁ and C chosen before the weights, the right-hand side and the mode. -/
theorem envelope {w : Weights m} (F : Face A b) {y : Point m} (hy : IsMode A w b y) :
    (T.widths w F y).Dominates w y ∧
    (∀ j, ((T.widths w F y).volume j : ℝ) ≤ T.cone * relMass A w b y) ∧
    relMass A w b y ≤ (T.widths w F y).total ∧
    ((T.widths w F y).total : ℝ) ≤ T.loss * relMass A w b y ∧
    ∀ (hne : (A.fiber b).Nonempty) (j),
      Real.logb 2 ((T.widths w F y).volume j) ≤ A.entropy w b hne + Real.logb 2 T.cone := by
  have hZ : 0 < relMass A w b y := lt_of_lt_of_le one_pos (one_le_relMass hy.1)
  have hC : coneLoss m F.dim T.entry ≤ T.cone :=
    Finset.single_le_sum (f := fun d => coneLoss m d T.entry) (fun d _ => coneLoss_nonneg _ _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le F.dim_le))
  have hG := T.entry_le F
  obtain ⟨h₁, h₂, h₃, -⟩ := EntropyFiber.envelope (w := w) hG hy
  have hV : ∀ j, ((T.widths w F y).volume j : ℝ) ≤ T.cone * relMass A w b y := fun j =>
    (h₁ j).trans (mul_le_mul_of_nonneg_right hC hZ.le)
  refine ⟨widths_dominate hG hy, hV, h₂, h₃.trans ?_, fun hne j =>
    logb_le_entropy (Widths.volume_pos _ j) hy (hV j) hne⟩
  refine mul_le_mul_of_nonneg_right ?_ hZ.le
  have h0 := coneLoss_nonneg m F.dim T.entry
  have hp : (2 : ℝ) ^ F.dim ≤ 2 ^ m := pow_le_pow_right₀ one_le_two F.dim_le
  have hJ : ((T.fan F).count : ℝ) ≤ T.labels := by exact_mod_cast T.labels_le F
  unfold loss
  gcongr

end FanFamily
end Uniform
end
end EntropyFiber
