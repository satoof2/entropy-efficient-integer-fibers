module
public import EntropyFiber.Fan
public import EntropyFiber.Faces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Circuits
open Matrix Triangulation
noncomputable section
variable {s m : ℕ}

/-! ## Integer vectors in a real kernel -/

/-- Real coordinates of an integer move. -/
def real (g : Move m) : Fin m → ℝ := fun i => (g i : ℝ)

@[simp] theorem real_apply (g : Move m) (i : Fin m) : real g i = (g i : ℝ) := rfl

theorem real_mulVec (A : Matrix (Fin s) (Fin m) ℤ) (g : Move m) :
    realMat A *ᵥ real g = fun i => ((A *ᵥ g) i : ℝ) := by
  funext i
  simp [realMat, real, mulVec, dotProduct]

def listed (S : Finset (Fin m)) (j : Fin S.card) : Fin m := (S.equivFin.symm j).val

theorem listed_inj (S : Finset (Fin m)) : Function.Injective (listed S) :=
  Subtype.val_injective.comp S.equivFin.symm.injective

theorem listed_surj {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) : ∃ j, listed S j = i :=
  ⟨S.equivFin ⟨i, hi⟩, by simp [listed]⟩

theorem listed_mulVec {R : Type} [Ring R] (A : Matrix (Fin s) (Fin m) R) (S : Finset (Fin m))
    {x : Fin m → R} (h0 : ∀ i ∉ S, x i = 0) :
    A.submatrix id (listed S) *ᵥ (x ∘ listed S) = A *ᵥ x := by
  funext r
  simp only [mulVec, dotProduct, submatrix_apply, id, Function.comp]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [h0 i hi, mul_zero],
    ← Finset.sum_coe_sort S fun i => A r i * x i]
  exact Equiv.sum_comp S.equivFin.symm fun i : S => A r i * x i

/-- A nonzero real solution supported on S forces a nonzero integer solution supported on S. -/
theorem integral_exists (A : Matrix (Fin s) (Fin m) ℤ) (S : Finset (Fin m)) {u : Fin m → ℝ}
    (hu : realMat A *ᵥ u = 0) (h0 : ∀ i ∉ S, u i = 0) (hne : u ≠ 0) :
    ∃ z : Move m, A *ᵥ z = 0 ∧ z ≠ 0 ∧ ∀ i ∉ S, z i = 0 := by
  obtain ⟨P⟩ := lattice_exists (A.submatrix id (listed S))
  have hk : u ∘ listed S ∈ LinearMap.ker (realMat (A.submatrix id (listed S))).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact (listed_mulVec (realMat A) S h0).trans hu
  rw [← P.realRange] at hk
  obtain ⟨x, hx⟩ := hk
  have hx0 : x ≠ 0 := by
    rintro rfl
    refine hne (funext fun i => ?_)
    by_cases hi : i ∈ S
    · obtain ⟨j, rfl⟩ := listed_surj hi
      rw [map_zero] at hx
      exact (congrFun hx j).symm
    · exact h0 i hi
  obtain ⟨k, _⟩ := Function.ne_iff.mp hx0
  have hy : P.B *ᵥ Pi.single k 1 ∈ LinearMap.ker (A.submatrix id (listed S)).mulVecLin := by
    rw [← P.integral]
    exact ⟨_, rfl⟩
  have hy0 : P.B *ᵥ Pi.single k 1 ≠ 0 := by
    intro h
    have := P.unique (h.trans (mulVec_zero P.B).symm)
    simpa using congrFun this k
  set z : Move m := Function.extend (listed S) (P.B *ᵥ Pi.single k 1) 0
  have hz : z ∘ listed S = P.B *ᵥ Pi.single k 1 :=
    funext fun j => (listed_inj S).extend_apply _ _ j
  have hz0 : ∀ i ∉ S, z i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ (S.equivFin.symm j).property)
  refine ⟨z, ?_, ?_, hz0⟩
  · rw [← listed_mulVec A S hz0, hz]
    exact hy
  · intro h
    exact hy0 (hz.symm.trans (by rw [h]; rfl))

/-! ## Removing a coordinate without changing signs -/

/-- Every nonzero entry of x has the sign of the corresponding entry of v. -/
def Conf (x v : Fin m → ℝ) : Prop := ∀ i, x i ≠ 0 → 0 < x i * v i

theorem Conf.zero {x v : Fin m → ℝ} (h : Conf x v) {i : Fin m} (hi : v i = 0) : x i = 0 := by
  by_contra hx
  simpa [hi] using h i hx

theorem Conf.nonneg {x v : Fin m → ℝ} (h : Conf x v) (i : Fin m) : 0 ≤ x i * v i := by
  by_cases hx : x i = 0
  · simp [hx]
  · exact (h i hx).le

theorem Conf.refl (v : Fin m → ℝ) : Conf v v := fun _ h => mul_self_pos.mpr h

theorem Conf.trans {x u v : Fin m → ℝ} (h : Conf x u) (h' : Conf u v) : Conf x v := by
  intro i hi
  have h₁ := h i hi
  have hu : u i ≠ 0 := fun hu => hi (h.zero hu)
  have h₂ := mul_pos h₁ (h' i hu)
  have h₃ : x i * u i * (u i * v i) = x i * v i * (u i * u i) := by ring
  have : 0 < x i * v i * (u i * u i) := h₃ ▸ h₂
  exact pos_of_mul_pos_left this (mul_self_nonneg _)

def supp (v : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_supp {v : Fin m → ℝ} {i : Fin m} : i ∈ supp v ↔ v i ≠ 0 := by simp [supp]

/-- Subtract h from u until the first coordinate vanishes. -/
theorem cut {u h : Fin m → ℝ} (hs : ∀ i, u i = 0 → h i = 0) (hp : ∃ i, 0 < h i * u i) :
    ∃ t > 0, (∃ i, u i ≠ 0 ∧ h i ≠ 0 ∧ u i = t * h i) ∧ Conf (u - t • h) u := by
  obtain ⟨i₀, hi₀⟩ := hp
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < h i * u i)
    (fun i => u i * u i / (h i * u i)) ⟨i₀, by simpa using hi₀⟩
  rw [Finset.mem_filter] at hi
  have hui : u i ≠ 0 := right_ne_zero_of_mul hi.2.ne'
  have hhi : h i ≠ 0 := left_ne_zero_of_mul hi.2.ne'
  have ht : 0 < u i * u i / (h i * u i) := div_pos (mul_self_pos.mpr hui) hi.2
  refine ⟨_, ht, ⟨i, hui, hhi, by field_simp⟩, fun k hk => ?_⟩
  set t := u i * u i / (h i * u i)
  have hk' : u k - t * h k ≠ 0 := hk
  have huk : u k ≠ 0 := fun h0 => hk' (by rw [h0, hs k h0]; ring)
  have hge : 0 ≤ (u k - t * h k) * u k := by
    rcases le_or_gt (h k * u k) 0 with hle | hlt
    · nlinarith [mul_self_nonneg (u k), mul_nonneg ht.le (neg_nonneg.mpr hle)]
    · have := (le_div_iff₀ hlt).mp (hmin k (by simpa using hlt))
      linarith [show (u k - t * h k) * u k = u k * u k - t * (h k * u k) by ring]
  exact lt_of_le_of_ne hge (mul_ne_zero hk' huk).symm

theorem card_lt {x u : Fin m → ℝ} (h : Conf x u) {i : Fin m} (hu : u i ≠ 0) (hx : x i = 0) :
    (supp x).card < (supp u).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, by simpa, by simpa⟩)
  intro k hk
  rw [mem_supp] at hk ⊢
  exact fun h0 => hk (h.zero h0)

/-! ## Circuits -/

variable {M : Model s m} {b : RHS s} (F : Face M b)

/-- ker A_I over the reals, extended by zero. -/
def kernel : Submodule ℝ (Fin m → ℝ) where
  carrier := {v | realMat M.A *ᵥ v = 0 ∧ ∀ i ∉ F.I, v i = 0}
  zero_mem' := ⟨mulVec_zero _, fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy =>
    ⟨by rw [mulVec_add, hx.1, hy.1, add_zero], fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' := fun t x hx =>
    ⟨by rw [mulVec_smul, hx.1, smul_zero], fun i hi => by simp [hx.2 i hi]⟩

variable {F}

theorem mem_kernel {v : Fin m → ℝ} :
    v ∈ kernel F ↔ (M.A.map Int.cast) *ᵥ v = 0 ∧ ∀ i ∉ F.I, v i = 0 := Iff.rfl

theorem real_mem {g : Move m} : real g ∈ kernel F ↔ F.kernel g := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [real_mulVec]
  refine and_congr ⟨fun h => funext fun i => ?_, fun h => ?_⟩ ?_
  · exact Int.cast_eq_zero.mp (congrFun h i)
  · funext i; simp [h]
  · simp

/-- Differences of real solutions lie in the kernel of the face. -/
theorem sub_mem {x y : Fin m → ℝ} (hx : M.realFeasible b x) (hy : M.realFeasible b y) :
    x - y ∈ kernel F :=
  ⟨by rw [mulVec_sub]; exact sub_eq_zero.mpr (hx.2.trans hy.2.symm),
    fun i hi => by simp [F.zero_off hx hi, F.zero_off hy hi]⟩

/-- A conformal direction whose support carries a one-dimensional kernel. -/
theorem ray_exists {v : Fin m → ℝ} (hv : v ∈ kernel F) (hne : v ≠ 0) :
    ∃ u ∈ kernel F, u ≠ 0 ∧ Conf u v ∧
      ∀ h ∈ kernel F, (∀ i, u i = 0 → h i = 0) → ∃ t : ℝ, h = t • u := by
  obtain ⟨u, ⟨hu, hu0, huv⟩, hmin⟩ := (measure fun u : Fin m → ℝ => (supp u).card).wf.has_min
    {u | u ∈ kernel F ∧ u ≠ 0 ∧ Conf u v} ⟨v, hv, hne, Conf.refl v⟩
  have key : ∀ h ∈ kernel F, (∀ i, u i = 0 → h i = 0) → (∃ i, 0 < h i * u i) →
      ∃ t : ℝ, h = t • u := by
    intro h hh hs hp
    obtain ⟨t, ht, ⟨i, hui, _, hi⟩, hc⟩ := cut hs hp
    have hz : u - t • h = 0 := by
      by_contra hw
      refine hmin _ ⟨(kernel F).sub_mem hu ((kernel F).smul_mem t hh), hw, hc.trans huv⟩ ?_
      exact card_lt hc hui (by simp [← hi])
    exact ⟨t⁻¹, by rw [sub_eq_zero.mp hz, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
  refine ⟨u, hu, hu0, huv, fun h hh hs => ?_⟩
  by_cases h0 : h = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
  have hi' : h i * u i ≠ 0 := mul_ne_zero hi fun hu => hi (hs i hu)
  rcases lt_or_gt_of_ne hi' with hlt | hgt
  · obtain ⟨t, ht⟩ := key (-h) ((kernel F).neg_mem hh) (fun i hi => by simp [hs i hi])
      ⟨i, by simpa using hlt⟩
    exact ⟨-t, by rw [neg_smul, ← ht, neg_neg]⟩
  · exact key h hh hs ⟨i, hgt⟩

theorem gcd_of_primitive {p : Move m} (hp : Primitive p) (hne : p ≠ 0) :
    Finset.univ.gcd (fun i => (p i).natAbs) = 1 := by
  set a := Finset.univ.gcd fun i => (p i).natAbs with ha
  have h0 : a ≠ 0 := by
    intro h
    rw [ha, Finset.gcd_eq_zero_iff] at h
    exact hne (funext fun i => Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i)))
  have := hp a (by exact_mod_cast Nat.pos_of_ne_zero h0) fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  exact_mod_cast this

/-- Every nonzero real kernel vector admits a primitive circuit with its signs. -/
theorem exists_circuit {v : Fin m → ℝ} (hv : v ∈ kernel F) (hne : v ≠ 0) :
    ∃ c, Circuit F c ∧ Conf (real c) v := by
  obtain ⟨u, hu, hu0, huv, hone⟩ := ray_exists hv hne
  obtain ⟨z, hz, hz0, hzs⟩ := integral_exists M.A (supp u) hu.1 (by simp) hu0
  obtain ⟨N, p, hN, hzp, hpr⟩ := primitive_part z hz0
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hz0 (by rw [hzp, smul_zero])
  have hzk : real z ∈ kernel F := real_mem.mpr ⟨hz, fun i hi => hzs i (by simp [hu.2 i hi])⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpz : real p = (N : ℝ)⁻¹ • real z := by
    funext i
    simp [hzp, hN']
  have hpk : real p ∈ kernel F := hpz ▸ (kernel F).smul_mem _ hzk
  have hps : ∀ i, u i = 0 → real p i = 0 := by
    intro i hi
    have : z i = 0 := hzs i (by simp [hi])
    rw [hpz, Pi.smul_apply, real_apply, this, Int.cast_zero, smul_zero]
  obtain ⟨t, ht⟩ := hone _ hpk hps
  have ht0 : t ≠ 0 := by
    rintro rfl
    refine hp0 (funext fun i => ?_)
    have := congrFun ht i
    simpa using this
  have hg := gcd_of_primitive hpr hp0
  have build : ∀ c : Move m, F.kernel c → c ≠ 0 → Finset.univ.gcd (fun i => (c i).natAbs) = 1 →
      ∀ r : ℝ, 0 < r → real c = r • u → ∃ c, Circuit F c ∧ Conf (real c) v := by
    intro c hc hc0 hcg r hr hcu
    have hiff : ∀ i, c i = 0 ↔ u i = 0 := by
      intro i
      have := congrFun hcu i
      simp only [real_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← Int.cast_eq_zero (α := ℝ), this, mul_eq_zero, or_iff_right hr.ne']
    refine ⟨c, ⟨hc, hc0, hcg, fun h hh hh0 hs i hi => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨r', hr'⟩ := hone (real h) (real_mem.mpr hh) fun i hi => by
        simp [hs i ((hiff i).mpr hi)]
      have hr0 : r' ≠ 0 := by
        rintro rfl
        refine hh0 (funext fun i => ?_)
        have := congrFun hr' i
        simpa using this
      have := congrFun hr' i
      simp only [real_apply, hi, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at this
      exact (hiff i).mpr ((mul_eq_zero.mp this.symm).resolve_left hr0)
    · have hui : u i ≠ 0 := fun h0 => hi (by simp [(hiff i).mpr h0])
      rw [hcu, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_pos hr (huv i hui)
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · refine build (-p) (real_mem.mp ?_) (neg_ne_zero.mpr hp0) (by simpa using hg) (-t)
      (neg_pos.mpr hlt) ?_
    · have : real (-p) = -real p := by funext i; simp
      exact this ▸ (kernel F).neg_mem hpk
    · rw [neg_smul, ← ht]
      funext i; simp
  · exact build p (real_mem.mp hpk) hp0 hg t hgt ht

/-- Independent circuits, without the count. -/
theorem decompose_aux : ∀ (k : ℕ) (v : Fin m → ℝ), v ∈ kernel F → (supp v).card ≤ k →
    ∃ (n : ℕ) (c : Fin n → Move m) (t : Fin n → ℝ), (∀ l, Circuit F (c l)) ∧ (∀ l, 0 < t l) ∧
      LinearIndependent ℝ (fun l => real (c l)) ∧ (∀ l, Conf (real (c l)) v) ∧
      v = ∑ l, t l • real (c l) := by
  have zero : ∃ (n : ℕ) (c : Fin n → Move m) (t : Fin n → ℝ), (∀ l, Circuit F (c l)) ∧
      (∀ l, 0 < t l) ∧ LinearIndependent ℝ (fun l => real (c l)) ∧
      (∀ l, Conf (real (c l)) 0) ∧ (0 : Fin m → ℝ) = ∑ l, t l • real (c l) :=
    ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, linearIndependent_empty_type,
      fun l => l.elim0, by simp⟩
  intro k
  induction k with
  | zero =>
    intro v _ hk
    have : v = 0 := by
      funext i
      by_contra hi
      exact Finset.notMem_empty i (Finset.card_eq_zero.mp (Nat.le_zero.mp hk) ▸ mem_supp.mpr hi)
    exact this ▸ zero
  | succ k ih =>
    intro v hv hk
    by_cases hne : v = 0
    · exact hne ▸ zero
    obtain ⟨c, hc, hcv⟩ := exists_circuit hv hne
    have hcp : ∃ i, 0 < real c i * v i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc.2.1
      exact ⟨i, hcv i (by simpa using hi)⟩
    obtain ⟨t, ht, ⟨i, hvi, hci, hi⟩, hw⟩ := cut (fun i => hcv.zero) hcp
    have hwi : (v - t • real c) i = 0 := by simp [hi]
    obtain ⟨n, c', t', hc', ht', hind, hconf, hsum⟩ := ih (v - t • real c)
      ((kernel F).sub_mem hv ((kernel F).smul_mem t (real_mem.mpr hc.1)))
      (Nat.lt_succ_iff.mp ((card_lt hw hvi hwi).trans_le hk))
    refine ⟨n + 1, Fin.cons c c', Fin.cons t t', Fin.cases hc hc', Fin.cases ht ht', ?_,
      Fin.cases hcv fun l => (hconf l).trans hw, ?_⟩
    · have he : (fun l => real ((Fin.cons c c' : Fin (n + 1) → Move m) l)) =
          Fin.cons (real c) fun l => real (c' l) := by
        funext l
        refine Fin.cases ?_ (fun _ => ?_) l <;> simp
      rw [he, linearIndependent_finCons]
      refine ⟨hind, fun hmem => hci ?_⟩
      have hle : Submodule.span ℝ (Set.range fun l => real (c' l)) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) := by
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        exact (hconf l).zero hwi
      exact hle hmem
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum, add_sub_cancel]

/-- Independent kernel directions number at most r. -/
theorem count_le {n : ℕ} {c : Fin n → Move m} (hc : ∀ l, F.kernel (c l))
    (h : LinearIndependent ℝ fun l => real (c l)) : n ≤ F.dim := by
  obtain ⟨P⟩ := resolved_exists F
  choose z hz using fun l => P.move_surj (c l) (hc l)
  let L : (Fin F.dim → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x => Function.extend (active F) (realMat P.B *ᵥ x) 0
      map_add' := fun x y => by
        funext i
        by_cases hi : ∃ j, active F j = i
        · obtain ⟨j, rfl⟩ := hi
          simp [(active_inj F).extend_apply, mulVec_add]
        · simp [Function.extend_apply' _ _ _ hi]
      map_smul' := fun a x => by
        funext i
        by_cases hi : ∃ j, active F j = i
        · obtain ⟨j, rfl⟩ := hi
          simp [(active_inj F).extend_apply, mulVec_smul]
        · simp [Function.extend_apply' _ _ _ hi] }
  have hL : (fun l => real (c l)) = L ∘ fun l => real (z l) := by
    funext l i
    change real (c l) i = Function.extend (active F) (realMat P.B *ᵥ real (z l)) 0 i
    rw [← hz l]
    by_cases hi : ∃ j, active F j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [(active_inj F).extend_apply, real_mulVec, real_apply, P.move_active]
    · rw [Function.extend_apply' _ _ _ hi, real_apply]
      simp [Resolved.move, Function.extend_apply' _ _ _ hi]
  rw [hL] at h
  simpa using (LinearIndependent.of_comp L h).fintype_card_le_finrank

/-- Lemma 8.3. Any real kernel vector is a positive combination of at most r independent
primitive circuits that never oppose its signs. The zero vector is the empty sum. -/
theorem decompose {v : Fin m → ℝ} (hv : v ∈ kernel F) :
    ∃ n ≤ F.dim, ∃ (c : Fin n → Move m) (t : Fin n → ℝ), (∀ l, Circuit F (c l)) ∧
      (∀ l, 0 < t l) ∧ LinearIndependent ℝ (fun l => real (c l)) ∧
      (∀ l, Conf (real (c l)) v) ∧ ∀ i, v i = ∑ l, t l * c l i := by
  obtain ⟨n, c, t, hc, ht, hi, hs, he⟩ := decompose_aux _ v hv le_rfl
  refine ⟨n, count_le (fun l => (hc l).1) hi, c, t, hc, ht, hi, hs, fun i => ?_⟩
  simpa [Finset.sum_apply] using congrFun he i

/-- No cancellation in any coordinate. -/
theorem abs_eq {n : ℕ} {c : Fin n → Move m} {t : Fin n → ℝ} {v : Fin m → ℝ}
    (hs : ∀ l, Conf (real (c l)) v) (he : ∀ i, v i = ∑ l, t l * c l i)
    (i : Fin m) : |v i| = ∑ l, t l * |(c l i : ℝ)| := by
  have hc : ∀ l, 0 ≤ (c l i : ℝ) * v i := fun l => (hs l).nonneg i
  rcases lt_trichotomy (v i) 0 with h | h | h
  · rw [abs_of_neg h, he i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [abs_of_nonpos (nonpos_of_mul_nonneg_left (hc l) h)]
    ring
  · rw [h, abs_zero]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    have : real (c l) i = 0 := (hs l).zero h
    rw [real_apply] at this
    simp [this]
  · rw [abs_of_pos h, he i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_left (hc l) h)]

/-- Directions of one decomposition agree in sign with each other. -/
theorem pair_nonneg {c d : Move m} {v : Fin m → ℝ} (hc : Conf (real c) v) (hd : Conf (real d) v)
    (i : Fin m) : 0 ≤ c i * d i := by
  by_cases hi : c i = 0
  · simp [hi]
  have hci := hc i (by simpa using hi)
  have hv : v i ≠ 0 := right_ne_zero_of_mul hci.ne'
  have h := mul_nonneg hci.le (hd.nonneg i)
  have h' : 0 ≤ ((c i : ℝ) * d i) * (v i * v i) := by
    simpa [mul_mul_mul_comm] using h
  exact_mod_cast nonneg_of_mul_nonneg_left h' (mul_self_pos.mpr hv)

/-! ## Finiteness and the constant C_I -/

/-- Two circuits with one sign pattern coincide. -/
theorem circuit_unique {g h : Move m} (hg : Circuit F g) (hh : Circuit F h)
    (hs : ∀ i, SignType.sign (g i) = SignType.sign (h i)) : g = h := by
  have h0 : ∀ i, g i = 0 ↔ h i = 0 := fun i => by rw [← sign_eq_zero_iff, hs i, sign_eq_zero_iff]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hg.2.1
  have hk : g k ≠ 0 := hk
  have hhk : h k ≠ 0 := fun h => hk ((h0 k).mpr h)
  have hz : h k • g - g k • h = 0 := by
    by_contra hne
    refine hk (hg.2.2.2 _ (real_mem.mp ?_) hne (fun i hi => ?_) k ?_)
    · have : real (h k • g - g k • h) = (h k : ℝ) • real g - (g k : ℝ) • real h := by
        funext i; simp
      rw [this]
      exact (kernel F).sub_mem ((kernel F).smul_mem _ (real_mem.mpr hg.1))
        ((kernel F).smul_mem _ (real_mem.mpr hh.1))
    · simp [hi, (h0 i).mp hi]
    · simp [mul_comm]
  have he : ∀ i, h k * g i = g k * h i := fun i => by
    have := congrFun hz i
    simpa [sub_eq_zero] using this
  have hn : (h k).natAbs = (g k).natAbs := by
    have := congrArg (Finset.univ.gcd (α := ℕ)) (funext fun i => by
      rw [← Int.natAbs_mul, he i, Int.natAbs_mul] :
      (fun i => (h k).natAbs * (g i).natAbs) = fun i => (g k).natAbs * (h i).natAbs)
    simpa [Finset.gcd_mul_left, hg.2.2.1, hh.2.2.1] using this
  have hk2 : h k = g k := by
    rcases Int.natAbs_eq_natAbs_iff.mp hn with h1 | h1
    · exact h1
    · have := hs k
      rw [h1, Left.sign_neg] at this
      exact absurd (SignType.self_eq_neg_iff.mp this) (by simpa using hk)
  funext i
  have := he i
  rw [hk2] at this
  exact mul_left_cancel₀ hk this

theorem circuits_finite (F : Face M b) : {g | Circuit F g}.Finite := by
  refine Set.Finite.of_injOn (f := fun g i => SignType.sign (g i)) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) (fun g hg h hh he => ?_) Set.finite_univ
  exact circuit_unique hg hh (congrFun he)

theorem circuit_exists (hr : 0 < F.dim) : ∃ g, Circuit F g := by
  obtain ⟨P⟩ := resolved_exists F
  have hne : P.move (Pi.single ⟨0, hr⟩ 1) ≠ 0 := by
    intro h
    have h0 : P.move 0 = 0 := by
      funext i
      by_cases hi : ∃ j, active F j = i
      · obtain ⟨j, rfl⟩ := hi
        simp [P.move_active]
      · simp [Resolved.move, Function.extend_apply' _ _ _ hi]
    simpa using congrFun (P.move_inj (h.trans h0.symm)) ⟨0, hr⟩
  obtain ⟨c, hc, _⟩ := exists_circuit (real_mem.mpr (P.move_kernel (Pi.single ⟨0, hr⟩ 1)))
    fun h => hne (funext fun i => by simpa using congrFun h i)
  exact ⟨c, hc⟩

theorem no_circuit (hr : F.dim = 0) (g : Move m) : ¬Circuit F g := by
  intro hg
  have := count_le (n := 1) (c := fun _ => g) (fun _ => hg.1)
    (LinearIndependent.of_subsingleton 0 fun h => hg.2.1 (funext fun i => by
      simpa using congrFun h i))
  omega

/-- C_I exists as soon as r > 0. -/
theorem max_exists (hr : 0 < F.dim) : ∃ c, CircuitMax F c := by
  obtain ⟨g₀, hg₀⟩ := circuit_exists hr
  obtain ⟨g, hg, hmax⟩ := (circuits_finite F).exists_maximalFor
    (fun g => Finset.univ.sup fun i => (g i).natAbs) _ ⟨g₀, hg₀⟩
  obtain ⟨k, _⟩ := Function.ne_iff.mp hg.2.1
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨k, Finset.mem_univ k⟩
    fun i => (g i).natAbs
  refine ⟨_, fun h hh j => ?_, g, hg, i, hi.symm⟩
  have hj := Finset.le_sup (f := fun i => (h i).natAbs) (Finset.mem_univ j)
  rcases le_total (Finset.univ.sup fun i => (h i).natAbs) (Finset.univ.sup fun i => (g i).natAbs)
    with h' | h'
  · exact hj.trans h'
  · exact hj.trans (hmax hh h')

theorem max_unique {c d : ℕ} (hc : CircuitMax F c) (hd : CircuitMax F d) : c = d := by
  obtain ⟨g, hg, i, rfl⟩ := hc.2
  obtain ⟨h, hh, j, rfl⟩ := hd.2
  exact le_antisymm (hd.1 g hg i) (hc.1 h hh j)

theorem max_pos {c : ℕ} (hc : CircuitMax F c) : 0 < c := by
  obtain ⟨g, hg, _⟩ := hc.2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hg.2.1
  exact (Int.natAbs_pos.mpr hi).trans_le (hc.1 g hg i)

theorem max_iff : (∃ c, CircuitMax F c) ↔ 0 < F.dim := by
  refine ⟨fun ⟨_, _, g, hg, _⟩ => Nat.pos_of_ne_zero fun h => no_circuit h g hg, max_exists⟩

end
end EntropyFiber.Circuits
