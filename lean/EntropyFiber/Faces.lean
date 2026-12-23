module
public import EntropyFiber.Contracts
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber
open Matrix
variable {s m : ℕ}

namespace Model
variable (A : Model s m) (b : RHS s)

/-! ## The real feasible set -/

/-- P_b. -/
def polytope : Set (Fin m → ℝ) := {x | A.realFeasible b x}

variable {A b}

theorem real_sum {x : Fin m → ℝ} (hx : A.realFeasible b x) : ∑ i, x i = A.N b := by
  simpa [mulVec, dotProduct, A.ones, N] using congrFun hx.2 A.total

theorem real_le {x : Fin m → ℝ} (hx : A.realFeasible b x) (i : Fin m) : x i ≤ A.N b := by
  rw [← real_sum hx]
  exact Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)

theorem real_of_mem {x : Point m} (hx : x ∈ A.fiber b) : A.realFeasible b (fun i => (x i : ℝ)) := by
  refine ⟨fun i => Nat.cast_nonneg _, ?_⟩
  funext i
  have := congrFun ((A.mem_fiber b).mp hx) i
  simp only [mulVec, dotProduct, map_apply] at this ⊢
  exact_mod_cast this

theorem polytope_convex : Convex ℝ (A.polytope b) := by
  intro x hx y hy t u ht hu htu
  refine ⟨fun i => add_nonneg (mul_nonneg ht (hx.1 i)) (mul_nonneg hu (hy.1 i)), ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, hx.2, hy.2, ← add_smul, htu, one_smul]

theorem polytope_closed : IsClosed (A.polytope b) := by
  have h₁ : IsClosed {x : Fin m → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h₁.inter (isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id)
    continuous_const)

/-- The total row bounds the whole feasible set. -/
theorem polytope_compact : IsCompact (A.polytope b) :=
  (isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := (0 : ℝ)) (b := A.N b)).of_isClosed_subset
    polytope_closed fun _ hx i _ => ⟨hx.1 i, real_le hx i⟩

/-- Both signs of a kernel direction are feasible near a point positive on its support. -/
theorem move {a c : Fin m → ℝ} (ha : A.realFeasible b a) (hc : (A.A.map Int.cast) *ᵥ c = 0)
    (h0 : ∀ i, a i = 0 → c i = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → A.realFeasible b (a + t • c) := by
  have h : ∀ᶠ t : ℝ in nhds 0, ∀ i, 0 ≤ a i + t * c i := by
    refine Filter.eventually_all.mpr fun i => ?_
    rcases (ha.1 i).eq_or_lt with h | h
    · exact Filter.Eventually.of_forall fun t => by rw [← h, h0 i h.symm]; simp
    · have hcont : Continuous fun t : ℝ => a i + t * c i := by fun_prop
      have := hcont.continuousAt (x := 0) |>.eventually (lt_mem_nhds (a := 0) (by simpa using h))
      exact this.mono fun _ h => h.le
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by positivity, fun t ht => ⟨fun i => h (by simp; linarith) i, ?_⟩⟩
  rw [mulVec_add, mulVec_smul, hc, smul_zero, add_zero, ha.2]

/-! ## Vertices from fixed integer matrices -/

section Vertex
variable (A) (S : Finset (Fin m))

def cols : Matrix (Fin s) S ℤ := A.A.submatrix id Subtype.val

/-- Positive exactly when the columns in S are independent. -/
def gram : ℤ := ((A.cols S)ᵀ * A.cols S).det

variable (b)

/-- The candidate solution on the columns S, multiplied by gram S. -/
def num : S → ℤ := (((A.cols S)ᵀ * A.cols S).adjugate * (A.cols S)ᵀ) *ᵥ b

/-- All rows are checked, including rows that are linearly dependent in the matrix. -/
def Accept : Prop := 0 < A.gram S ∧ (∀ i, 0 ≤ A.num b S i) ∧ A.cols S *ᵥ A.num b S = A.gram S • b

instance : Decidable (A.Accept b S) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The rational point of an accepted set. -/
def vertex : Fin m → ℚ := fun i => if h : i ∈ S then A.num b S ⟨i, h⟩ / A.gram S else 0

/-- Accepted sets. A degenerate vertex may be listed by several sets. -/
def vertices : Finset (Finset (Fin m)) := Finset.univ.filter (A.Accept b)

/-- The coordinates that are positive at some accepted vertex. -/
def active : Finset (Fin m) := Finset.univ.filter fun i => ∃ S ∈ A.vertices b, 0 < A.vertex b S i

end Vertex

theorem mulVec_cols (S : Finset (Fin m)) {x : Fin m → ℝ} (h0 : ∀ i ∉ S, x i = 0) :
    (A.cols S).map Int.cast *ᵥ (fun i : S => x i) = (A.A.map Int.cast) *ᵥ x := by
  funext r
  simp only [mulVec, dotProduct, map_apply, cols, submatrix_apply, id]
  rw [Finset.univ_eq_attach, Finset.sum_attach S fun i => (A.A r i : ℝ) * x i]
  exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [h0 i hi, mul_zero]

/-- Any real solution supported on S has the prescribed numerators. -/
theorem num_eq (S : Finset (Fin m)) {x : Fin m → ℝ} (h0 : ∀ i ∉ S, x i = 0)
    (hx : (A.A.map Int.cast) *ᵥ x = fun i => (b i : ℝ)) (i : S) :
    (A.num b S i : ℝ) = A.gram S * x i := by
  set R : Matrix (Fin s) S ℝ := (A.cols S).map Int.cast with hR
  have hG : ((A.cols S)ᵀ * A.cols S).map (Int.castRingHom ℝ) = Rᵀ * R := by
    rw [Matrix.map_mul]; rfl
  have hadj : ((A.cols S)ᵀ * A.cols S).adjugate.map (Int.castRingHom ℝ) = (Rᵀ * R).adjugate := by
    rw [← hG]; exact RingHom.map_adjugate _ _
  have hdet : (A.gram S : ℝ) = (Rᵀ * R).det := by
    rw [← hG]; exact RingHom.map_det (Int.castRingHom ℝ) _
  have h₁ : (fun j => (A.num b S j : ℝ)) = ((Rᵀ * R).adjugate * Rᵀ) *ᵥ fun r => (b r : ℝ) := by
    have : ((Rᵀ * R).adjugate * Rᵀ) =
        (((A.cols S)ᵀ * A.cols S).adjugate * (A.cols S)ᵀ).map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul, hadj]; rfl
    rw [this]
    funext j
    simp [num, mulVec, dotProduct]
  have h₂ := congrFun h₁ i
  rw [← hx, ← mulVec_cols S h0, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, smul_mulVec,
    one_mulVec] at h₂
  rw [h₂, hdet]
  rfl

theorem gram_pos {S : Finset (Fin m)}
    (h : ∀ c : Fin m → ℝ, (A.A.map Int.cast) *ᵥ c = 0 → (∀ i ∉ S, c i = 0) → c = 0) :
    0 < A.gram S := by
  classical
  set R : Matrix (Fin s) S ℝ := (A.cols S).map Int.cast with hR
  have inj : Function.Injective R.mulVec := by
    rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    let e : Fin m → ℝ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0
    have he : ∀ i ∉ S, e i = 0 := fun i hi => dite_eq_right hi
    have hc' : (fun i : S => e i) = c := funext fun i => dite_eq_left i.2
    have := h e (by rw [← mulVec_cols S he, hc']; exact hc) he
    rw [← hc', this]
    rfl
  have hp := (PosDef.conjTranspose_mul_self R inj).det_pos
  have hdet : (A.gram S : ℝ) = (Rᵀ * R).det := by
    have : ((A.cols S)ᵀ * A.cols S).map (Int.castRingHom ℝ) = Rᵀ * R := by
      rw [Matrix.map_mul]; rfl
    rw [← this]; exact RingHom.map_det (Int.castRingHom ℝ) _
  rw [conjTranspose_eq_transpose_of_trivial, ← hdet] at hp
  exact_mod_cast hp

theorem vertex_feasible {S : Finset (Fin m)} (h : A.Accept b S) :
    A.realFeasible b (fun i => (A.vertex b S i : ℝ)) := by
  obtain ⟨hd, hn, he⟩ := h
  have hd' : (0 : ℝ) < A.gram S := by exact_mod_cast hd
  constructor
  · intro i
    show (0 : ℝ) ≤ ((A.vertex b S i : ℚ) : ℝ)
    unfold vertex
    split
    · next hi =>
      have : (0 : ℝ) ≤ A.num b S ⟨i, hi⟩ := by exact_mod_cast hn _
      push_cast
      positivity
    · simp
  · rw [← mulVec_cols S (fun i hi => by simp [vertex, hi])]
    funext r
    have h₁ : ∑ j : S, (A.cols S r j : ℝ) * A.num b S j = A.gram S * b r := by
      have := congrFun he r
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
    have hv : ∀ j : S, (A.vertex b S j : ℝ) = A.num b S j / A.gram S := fun j => by
      rw [vertex, dite_eq_left j.2]; push_cast; rfl
    calc _ = ∑ j : S, (A.cols S r j : ℝ) * A.vertex b S j := rfl
      _ = (∑ j : S, (A.cols S r j : ℝ) * A.num b S j) / A.gram S := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by rw [hv, mul_div_assoc]
      _ = _ := by rw [h₁]; field_simp

/-- A solution supported on an accepted set is its vertex. -/
theorem vertex_unique {S : Finset (Fin m)} (hd : 0 < A.gram S) {x : Fin m → ℝ}
    (h0 : ∀ i ∉ S, x i = 0) (hx : (A.A.map Int.cast) *ᵥ x = fun i => (b i : ℝ)) (i : Fin m) :
    (A.vertex b S i : ℝ) = x i := by
  have hd' : (A.gram S : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold vertex
  split
  · next hi =>
    push_cast
    rw [num_eq S h0 hx ⟨i, hi⟩]
    field_simp
  · next hi => rw [h0 i hi]; simp

/-- The support of an extreme point is accepted. -/
theorem accept_of_extreme {x : Fin m → ℝ} (hx : x ∈ (A.polytope b).extremePoints ℝ) :
    A.Accept b (Finset.univ.filter fun i => x i ≠ 0) := by
  classical
  set S := Finset.univ.filter fun i => x i ≠ 0
  have hS : ∀ i, i ∉ S ↔ x i = 0 := by simp [S]
  have hf : A.realFeasible b x := hx.1
  have hd : 0 < A.gram S := by
    refine gram_pos fun c hc h0 => ?_
    obtain ⟨δ, hδ, h⟩ := move hf hc fun i hi => h0 i ((hS i).mpr hi)
    have h₁ := h δ (abs_of_pos hδ).le
    have h₂ := h (-δ) (by rw [abs_neg, abs_of_pos hδ])
    have := hx.2 h₁ h₂ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext i; simp; ring⟩
    have hz : δ • c = 0 := by simpa using this
    exact (smul_eq_zero.mp hz).resolve_left hδ.ne'
  have hn := num_eq (b := b) S (fun i hi => (hS i).mp hi) hf.2
  have hd' : (0 : ℝ) < A.gram S := by exact_mod_cast hd
  refine ⟨hd, fun i => ?_, ?_⟩
  · have : (0 : ℝ) ≤ A.num b S i := by rw [hn]; exact mul_nonneg hd'.le (hf.1 _)
    exact_mod_cast this
  · funext r
    have h₁ := congrFun ((mulVec_cols S fun i hi => (hS i).mp hi).trans hf.2) r
    simp only [mulVec, dotProduct, map_apply] at h₁
    have : (∑ j, (A.cols S r j : ℝ) * A.num b S j) = A.gram S * b r := by
      rw [← h₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hn]; ring
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this

/-- Completeness of the enumeration: accepted sets give the extreme points and nothing else. -/
theorem extreme_iff {x : Fin m → ℝ} : x ∈ (A.polytope b).extremePoints ℝ ↔
    ∃ S ∈ A.vertices b, ∀ i, (A.vertex b S i : ℝ) = x i := by
  constructor
  · intro hx
    have ha := accept_of_extreme hx
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      vertex_unique ha.1 (by simp) hx.1.2⟩
  · rintro ⟨S, hS, h⟩
    have ha := (Finset.mem_filter.mp hS).2
    obtain rfl : (fun i => (A.vertex b S i : ℝ)) = x := funext h
    refine ⟨vertex_feasible ha, fun y hy z hz hyz => ?_⟩
    obtain ⟨t, u, ht, hu, _, e⟩ := hyz
    refine (funext (vertex_unique ha.1 (fun i hi => ?_) hy.2)).symm
    have h₀ := congrFun e i
    simp only [vertex, hi, dite_false, Rat.cast_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h₀
    have h₁ := mul_nonneg ht.le (hy.1 i)
    have h₂ := mul_nonneg hu.le (hz.1 i)
    exact (mul_eq_zero.mp (by linarith)).resolve_left ht.ne'

/-- Every real solution is a convex combination of the listed vertices. -/
theorem polytope_hull : A.polytope b =
    convexHull ℝ {x : Fin m → ℝ | ∃ S ∈ A.vertices b, ∀ i, (A.vertex b S i : ℝ) = x i} := by
  have he : {x : Fin m → ℝ | ∃ S ∈ A.vertices b, ∀ i, (A.vertex b S i : ℝ) = x i} =
      (A.polytope b).extremePoints ℝ := Set.ext fun _ => extreme_iff.symm
  have hf : {x : Fin m → ℝ | ∃ S ∈ A.vertices b, ∀ i, (A.vertex b S i : ℝ) = x i}.Finite := by
    refine ((A.vertices b).finite_toSet.image fun S i => (A.vertex b S i : ℝ)).subset ?_
    rintro x ⟨S, hS, h⟩
    exact ⟨S, hS, funext h⟩
  rw [← hf.isClosed_convexHull ℝ |>.closure_eq, he]
  exact (closure_convexHull_extremePoints polytope_compact polytope_convex).symm

/-! ## Feasibility and the support -/

theorem feasible_iff : (∃ x, A.realFeasible b x) ↔ (A.vertices b).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := polytope_compact.extremePoints_nonempty ⟨x, hx⟩
    obtain ⟨S, hS, _⟩ := extreme_iff.mp hz
    exact ⟨S, hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨_, vertex_feasible (Finset.mem_filter.mp hS).2⟩

/-- The decision uses only integer arithmetic on fixed matrices. -/
instance (A : Model s m) (b : RHS s) : Decidable (∃ x, A.realFeasible b x) :=
  decidable_of_iff _ feasible_iff.symm

theorem active_iff {i : Fin m} : i ∈ A.active b ↔ ∃ x, A.realFeasible b x ∧ 0 < x i := by
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨_, vertex_feasible (Finset.mem_filter.mp hS).2, by exact_mod_cast h⟩
  · rintro ⟨x, hx, hi⟩
    by_contra! hn
    have hsub : A.polytope b ⊆ {x | x i ≤ 0} := by
      rw [polytope_hull]
      refine convexHull_min ?_ (convex_halfSpace_le (LinearMap.proj i).isLinear 0)
      rintro z ⟨S, hS, h⟩
      rw [Set.mem_ofPred_eq, ← h i]
      exact_mod_cast hn S hS
    exact absurd (hsub hx) (not_le.mpr hi)

/-- The face of a feasible right-hand side. -/
def face (A : Model s m) (b : RHS s) (h : (A.vertices b).Nonempty) : Face A b :=
  ⟨A.active b, feasible_iff.mpr h, fun _ => active_iff⟩

theorem face_unique (F : Face A b) : F.I = A.active b := by
  ext i; rw [F.active, active_iff]

/-- The mean over the accepted sets, with repetitions of degenerate vertices. -/
def center (A : Model s m) (b : RHS s) : Fin m → ℚ :=
  fun i => (∑ S ∈ A.vertices b, A.vertex b S i) / (A.vertices b).card

/-- One rational solution is positive on the whole support. -/
theorem center_spec (h : (A.vertices b).Nonempty) :
    A.realFeasible b (fun i => (A.center b i : ℝ)) ∧
    (∀ i, 0 < A.center b i ↔ i ∈ A.active b) ∧ ∀ i ∉ A.active b, A.center b i = 0 := by
  have hc : (0 : ℝ) < (A.vertices b).card := by exact_mod_cast h.card_pos
  have hcq : (0 : ℚ) < (A.vertices b).card := by exact_mod_cast h.card_pos
  have hv : ∀ S ∈ A.vertices b, A.realFeasible b (fun i => (A.vertex b S i : ℝ)) :=
    fun S hS => vertex_feasible (Finset.mem_filter.mp hS).2
  have hf : A.realFeasible b (fun i => (A.center b i : ℝ)) := by
    have : (fun i => (A.center b i : ℝ)) =
        ∑ S ∈ A.vertices b, (1 / ((A.vertices b).card : ℝ)) • fun i => (A.vertex b S i : ℝ) := by
      funext i
      simp only [center, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      push_cast
      ring
    rw [this]
    exact polytope_convex.sum_mem (fun _ _ => by positivity) (by simp [hc.ne']) hv
  have hp : ∀ i, 0 < A.center b i ↔ i ∈ A.active b := by
    intro i
    have h0 : ∀ S ∈ A.vertices b, 0 ≤ A.vertex b S i := fun S hS =>
      Rat.cast_nonneg.mp ((hv S hS).1 i)
    rw [center, div_pos_iff_of_pos_right hcq, Finset.sum_pos_iff_of_nonneg h0]
    simp [active]
  refine ⟨hf, hp, fun i hi => le_antisymm (not_lt.mp fun h => hi ((hp i).mp h)) ?_⟩
  exact Rat.cast_nonneg.mp (hf.1 i)

end Model

/-! ## Relative interior and small cases -/

namespace Face
variable {A : Model s m} {b : RHS s} (F : Face A b)

include F in
theorem vertices_nonempty : (A.vertices b).Nonempty := Model.feasible_iff.mp F.inhabited

theorem zero_off {x : Fin m → ℝ} (hx : A.realFeasible b x) {i : Fin m} (hi : i ∉ F.I) : x i = 0 :=
  le_antisymm (not_lt.mp fun h => hi ((F.active i).mpr ⟨x, hx, h⟩)) (hx.1 i)

/-- Lemma 8.1. -/
theorem interior : ∃ u, A.realFeasible b u ∧ (∀ i ∈ F.I, 0 < u i) ∧ ∀ i ∉ F.I, u i = 0 := by
  obtain ⟨h, h₁, h₂⟩ := Model.center_spec F.vertices_nonempty
  rw [Model.face_unique F]
  exact ⟨_, h, fun i hi => by exact_mod_cast (h₁ i).mpr hi, fun i hi => by simp [h₂ i hi]⟩

/-- Every kernel direction of the face can be followed for a while with either sign. -/
theorem move {a c : Fin m → ℝ} (ha : A.realFeasible b a) (hp : ∀ i ∈ F.I, 0 < a i)
    (hc : (A.A.map Int.cast) *ᵥ c = 0) (h0 : ∀ i ∉ F.I, c i = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → A.realFeasible b (a + t • c) :=
  Model.move ha hc fun i hi => h0 i fun h => (hp i h).ne' hi

/-- In dimension zero there is one real solution. -/
theorem unique_of_dim_zero (h : F.dim = 0) {x y : Fin m → ℝ} (hx : A.realFeasible b x)
    (hy : A.realFeasible b y) : x = y := by
  classical
  set R : Matrix (Fin s) F.I ℝ := Matrix.of fun i j => (A.A i j.val : ℝ) with hR
  have hr : F.I.card ≤ R.rank := Nat.sub_eq_zero_iff_le.mp h
  have hk : LinearMap.ker R.mulVecLin = ⊥ := by
    have := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    rw [← Submodule.finrank_eq_zero (R := ℝ)]
    unfold Matrix.rank at hr
    omega
  have he : (A.cols F.I).map Int.cast = R := rfl
  have h₁ : (fun i : F.I => x i) = fun i : F.I => y i := by
    refine LinearMap.ker_eq_bot.mp hk ?_
    rw [mulVecLin_apply, mulVecLin_apply, ← he, Model.mulVec_cols _ fun i hi => F.zero_off hx hi,
      Model.mulVec_cols _ fun i hi => F.zero_off hy hi, hx.2, hy.2]
  funext i
  by_cases hi : i ∈ F.I
  · exact congrFun h₁ ⟨i, hi⟩
  · rw [F.zero_off hx hi, F.zero_off hy hi]

end Face

namespace Model
variable {A : Model s m} {b : RHS s}

theorem infeasible_of_neg (h : A.N b < 0) : ¬∃ x, A.realFeasible b x := by
  rintro ⟨x, hx⟩
  have h₁ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hx.1 i
  rw [real_sum hx] at h₁
  exact absurd (by exact_mod_cast h₁ : 0 ≤ A.N b) (not_le.mpr h)

/-- At total zero all equations must hold at the origin, and then the only solution is integral. -/
theorem total_zero (h : A.N b = 0) :
    ((∃ x, A.realFeasible b x) ↔ b = 0) ∧ (b = 0 → A.fiber b = {0}) ∧ (b ≠ 0 → A.fiber b = ∅) := by
  have zero : ∀ {x : Fin m → ℝ}, A.realFeasible b x → x = 0 := fun hx => funext fun i =>
    le_antisymm (by simpa [h] using real_le hx i) (hx.1 i)
  have hb : (∃ x, A.realFeasible b x) → b = 0 := by
    rintro ⟨x, hx⟩
    have := hx.2
    rw [zero hx, mulVec_zero] at this
    exact funext fun i => by simpa using (congrFun this i).symm
  refine ⟨⟨hb, ?_⟩, ?_, fun hn => Finset.eq_empty_of_forall_notMem fun x hx =>
    hn (hb ⟨_, real_of_mem hx⟩)⟩
  · rintro rfl
    exact ⟨0, fun _ => le_rfl, by rw [mulVec_zero]; funext i; simp⟩
  · rintro rfl
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      have := zero (real_of_mem hx)
      exact funext fun i => by simpa using congrFun this i
    · rintro rfl
      rw [mem_fiber, feasible]
      funext i
      simp [mulVec, dotProduct]

theorem active_empty_iff (h : ∃ x, A.realFeasible b x) : A.active b = ∅ ↔ A.N b = 0 := by
  obtain ⟨x, hx⟩ := h
  constructor
  · intro he
    have : ∀ i, x i = 0 := fun i => le_antisymm (not_lt.mp fun hi => by
      have := active_iff.mpr ⟨x, hx, hi⟩; simp [he] at this) (hx.1 i)
    have := real_sum hx
    simp only [‹∀ i, x i = 0›, Finset.sum_const_zero] at this
    exact_mod_cast this.symm
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨z, hz, hp⟩ := active_iff.mp hi
    exact absurd (real_le hz i) (by simpa [h] using hp)

theorem fiber_empty_of_infeasible (h : A.vertices b = ∅) : A.fiber b = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx =>
    Finset.not_nonempty_empty (h ▸ feasible_iff.mp ⟨_, real_of_mem hx⟩)

/-- Forced zeros of the face are zero at every integer point. -/
theorem forced_zero {x : Point m} (hx : x ∈ A.fiber b) {i : Fin m} (hi : i ∉ A.active b) :
    x i = 0 := by
  by_contra hn
  exact hi (active_iff.mpr ⟨_, real_of_mem hx, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)⟩)

end Model
end EntropyFiber
