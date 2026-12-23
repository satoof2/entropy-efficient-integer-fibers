module

public import EntropyFiber.Graver
public import EntropyFiber.Proximity
public import EntropyFiber.Machine
public import EntropyFiber.Roots
public import EntropyFiber.ElimCost
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Data.List.GetD

/-!
# Ticket 18: listing every mode and certifying emptiness (Chapter 9)

The reference procedure follows Sections 9.1, 9.10–9.13 of the manuscript.

* Face selection (9.1): the active set `M.active b` is computed by fixed small matrices
  (ticket 09). Its dimension is a function of the support alone (`dimOf`).
* r = 0 (9.1): the unique real point is the rational `M.center b`; the fiber is the integer
  point it defines when every denominator is one, and empty otherwise (`zeroModes`).
* r > 0 (9.10–9.11): one integer cell `[j, j+1]` per coordinate root is widened by a radius
  `R` with `Near M R`. The computable `bound M = m · (m+1) · m! · max(1, s·a²)^(m+1) + 1`
  (a the largest entry) qualifies by Cramer's rule on circuits and Theorem C of ticket 12.
* Certification (9.12–9.13): feasibility `Ax = b` and the fixed-length rational step ratio over
  any finite move set between the Graver basis and the integer kernel (ticket 13).

Unfinished parts of tickets 16 and EXT-17 enter only as explicit arguments:
`RootCover` (integer cells covering every fitted coordinate) or `FitPolys`
(nonzero integer polynomials vanishing at the fitted coordinates, combined with the proved
cover of EXT-17), and, for the public statement `AllModes`, a machine program implementing the
reference list (`Implements`).
-/

@[expose] public section

namespace EntropyFiber.Modes

open Graver Proximity Circuits

variable {s m : ℕ}

/-! ## The face depends on its support only -/

section Support
variable (M : Model s m)

/-- Kernel dimension of a support set, as in `Face.dim`. -/
noncomputable def dimOf (I : Finset (Fin m)) : ℕ :=
  I.card - (Matrix.of fun i (j : ↥I) => (M.A i j.val : ℝ)).rank

variable {M}

theorem dim_eq {b : RHS s} (F : Face M b) : F.dim = dimOf M F.I := rfl

theorem circuit_congr {b b' : RHS s} {F : Face M b} {F' : Face M b'} (h : F.I = F'.I)
    (g : Move m) : Circuit F g ↔ Circuit F' g := by
  simp only [Circuit, Face.kernel, h]

theorem circuitMax_congr {b b' : RHS s} {F : Face M b} {F' : Face M b'} (h : F.I = F'.I)
    (c : ℕ) : CircuitMax F c ↔ CircuitMax F' c := by
  simp only [CircuitMax, circuit_congr h]

end Support

/-! ## A radius fixed by the model -/

section Radius
variable (M : Model s m)

/-- The value `F.dim * C_I` of Theorem C for a support set; at most one value occurs. -/
noncomputable def reach (I : Finset (Fin m)) : ℕ :=
  sSup {k | ∃ (b : RHS s) (F : Face M b) (c : ℕ), F.I = I ∧ CircuitMax F c ∧ k = F.dim * c}

variable {M}

theorem le_reach {b : RHS s} (F : Face M b) {c : ℕ} (hc : CircuitMax F c) :
    F.dim * c ≤ reach M F.I := by
  apply le_csSup
  · refine (Set.Subsingleton.finite ?_).bddAbove
    rintro _ ⟨b₁, F₁, c₁, h₁, hc₁, rfl⟩ _ ⟨b₂, F₂, c₂, h₂, hc₂, rfl⟩
    have hI : F₁.I = F₂.I := h₁.trans h₂.symm
    rw [max_unique ((circuitMax_congr hI c₁).mp hc₁) hc₂, dim_eq, dim_eq, hI]
  · exact ⟨b, F, c, rfl, hc, rfl⟩

variable (M)

/-- A proximity radius valid for every right-hand side, face, fit and weight. -/
noncomputable def radius : ℕ := 1 + ∑ I : Finset (Fin m), reach M I

variable {M}

theorem one_le_radius : 1 ≤ radius M := Nat.le_add_right 1 _

/-- Theorem C with a constant independent of `b`, including dimension zero. -/
theorem mode_near {w : Weights m} {b : RHS s} {F : Face M b} (f : Fit F w) {y : Point m}
    (hy : IsMode M w b y) (i : Fin m) : |(y i : ℝ) - f.a i| < radius M := by
  have h1 : (1 : ℝ) ≤ radius M := by exact_mod_cast one_le_radius
  rcases Nat.eq_zero_or_pos F.dim with h | h
  · rw [f.dim_zero h hy.1 i, sub_self, abs_zero]
    linarith
  · obtain ⟨c, hc⟩ := max_exists h
    have hle : F.dim * c < radius M := by
      have := Finset.single_le_sum (f := reach M) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ F.I)
      have := le_reach F hc
      unfold radius
      omega
    calc |(y i : ℝ) - f.a i| < ((F.dim * c : ℕ) : ℝ) := proximity f hc hy i
      _ ≤ radius M := by exact_mod_cast hle.le

end Radius

/-! ## A computable radius by Cramer's rule -/

/-- `R` bounds the distance from every mode to every fit, for all weights and right-hand sides. -/
def Near (M : Model s m) (R : ℕ) : Prop :=
  ∀ (w : Weights m) (b : RHS s) (F : Face M b) (f : Fit F w) (y : Point m),
    IsMode M w b y → ∀ i, |(y i : ℝ) - f.a i| < R

theorem Near.mono {M : Model s m} {R R' : ℕ} (h : Near M R) (le : R ≤ R') : Near M R' :=
  fun w b F f y hy i => (h w b F f y hy i).trans_le (by exact_mod_cast le)

theorem near_radius (M : Model s m) : Near M (radius M) :=
  fun _ _ _ f _ hy i => mode_near f hy i

section Bound
open Matrix

variable (M : Model s m)

/-- Largest absolute entry of the fixed matrix. -/
def entryMax : ℕ := Finset.univ.sup fun p : Fin s × Fin m => (M.A p.1 p.2).natAbs

/-- Bound for column inner products, at least one. -/
def gramMax : ℕ := max 1 (s * entryMax M ^ 2)

/-- Every circuit entry is at most this constant (`circuit_le`). -/
def circuitBound : ℕ := (m + 1) * m.factorial * gramMax M ^ (m + 1)

/-- Computable proximity radius of the fixed model (`near_bound`). -/
def bound : ℕ := m * circuitBound M + 1

variable {M}

theorem entry_le (r : Fin s) (i : Fin m) : (M.A r i).natAbs ≤ entryMax M :=
  Finset.le_sup (f := fun p : Fin s × Fin m => (M.A p.1 p.2).natAbs) (Finset.mem_univ (r, i))

theorem one_le_gramMax : 1 ≤ gramMax M := le_max_left _ _

theorem inner_le (i j : Fin m) : |∑ r, M.A r i * M.A r j| ≤ (gramMax M : ℤ) := by
  calc |∑ r, M.A r i * M.A r j| ≤ ∑ r, |M.A r i * M.A r j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin s, ((entryMax M ^ 2 : ℕ) : ℤ) := Finset.sum_le_sum fun r _ => by
        have h1 : |M.A r i| ≤ (entryMax M : ℤ) := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast entry_le (M := M) r i
        have h2 : |M.A r j| ≤ (entryMax M : ℤ) := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast entry_le (M := M) r j
        rw [abs_mul]
        push_cast
        rw [sq]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = ((s * entryMax M ^ 2 : ℕ) : ℤ) := by simp
    _ ≤ gramMax M := by exact_mod_cast le_max_right _ _

/-- A primitive vector proportional to an integer vector is entrywise no larger. -/
theorem natAbs_le_of_mul_eq {g v : Move m} {p q : ℤ} (hq : q ≠ 0)
    (hgcd : Finset.univ.gcd (fun i => (g i).natAbs) = 1) (h : ∀ i, q * g i = p * v i)
    (i : Fin m) : (g i).natAbs ≤ (v i).natAbs := by
  have hdvd : p.natAbs ∣ q.natAbs := by
    have : p.natAbs ∣ Finset.univ.gcd (fun i => q.natAbs * (g i).natAbs) :=
      Finset.dvd_gcd fun j _ => ⟨(v j).natAbs, by rw [← Int.natAbs_mul, ← Int.natAbs_mul, h j]⟩
    simpa [Finset.gcd_mul_left, hgcd] using this
  have hq' : 0 < q.natAbs := Int.natAbs_pos.mpr hq
  have hle : p.natAbs ≤ q.natAbs := Nat.le_of_dvd hq' hdvd
  have e : q.natAbs * (g i).natAbs = p.natAbs * (v i).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, h i]
  have : q.natAbs * (g i).natAbs ≤ q.natAbs * (v i).natAbs := e ▸ Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left this hq'

/-- Cramer's rule on the support of a circuit: entries are bounded by the matrix alone. -/
theorem circuit_le {b : RHS s} {F : Face M b} {g : Move m} (hg : Circuit F g) (i : Fin m) :
    (g i).natAbs ≤ circuitBound M := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hg.2.1
  have hj₀ : g j₀ ≠ 0 := hj₀
  set T : Finset (Fin m) := Finset.univ.filter fun i => g i ≠ 0 ∧ i ≠ j₀ with hT
  have hj₀T : j₀ ∉ T := by simp [hT]
  have hmemT : ∀ i, g i ≠ 0 → i ≠ j₀ → i ∈ T := fun i h1 h2 =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  let AT : Matrix (Fin s) T ℤ := fun r t => M.A r t.val
  let N : Matrix T T ℤ := ATᵀ * AT
  let col : Fin s → ℤ := fun r => M.A r j₀
  let y : T → ℤ := ATᵀ *ᵥ col
  let gT : T → ℤ := fun t => g t.val
  have hsplit : ∀ f : Fin m → ℤ, (∀ i, g i = 0 → f i = 0) →
      ∑ i, f i = ∑ t : T, f t.val + f j₀ := by
    intro f hf
    rw [Finset.sum_coe_sort T f]
    have : ∑ i, f i = ∑ i ∈ insert j₀ T, f i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_).symm
      by_contra hgi
      apply hi
      by_cases hij : i = j₀
      · exact hij ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hmemT i hgi hij)
    rw [this, Finset.sum_insert hj₀T, add_comm]
  have hAT : AT *ᵥ gT = -(g j₀) • col := by
    funext r
    have h0 := congrFun hg.1.1 r
    simp only [mulVec, dotProduct, Pi.zero_apply] at h0
    rw [hsplit (fun i => M.A r i * g i) (fun i hi => by simp [hi])] at h0
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, AT, gT, col]
    linarith
  have hN : N *ᵥ gT = -(g j₀) • y := by
    change (ATᵀ * AT) *ᵥ gT = _
    rw [← mulVec_mulVec, hAT, mulVec_smul]
  have hdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hNv⟩ := (exists_mulVec_eq_zero_iff (M := N)).mpr h0
    change (ATᵀ * AT) *ᵥ v = 0 at hNv
    have hAv : AT *ᵥ v = 0 := by
      apply dotProduct_self_eq_zero.mp
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hNv, zero_dotProduct]
    let h : Move m := fun i => if hi : i ∈ T then v ⟨i, hi⟩ else 0
    have hzero : ∀ i, i ∉ T → h i = 0 := fun i hi => by simp [h, hi]
    have hker : F.kernel h := by
      refine ⟨funext fun r => ?_, fun i hi => hzero i fun hT' => ?_⟩
      · have e : ∑ i, M.A r i * h i = ∑ t : T, M.A r t.val * v t := by
          rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by simp [hzero i hi],
            ← Finset.sum_coe_sort T]
          exact Finset.sum_congr rfl fun t _ => by simp [h]
        simp only [mulVec, dotProduct, Pi.zero_apply]
        rw [e]
        exact congrFun hAv r
      · exact (Finset.mem_filter.mp hT').2.1 (hg.1.2 i hi)
    have hne : h ≠ 0 := by
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
      exact Function.ne_iff.mpr ⟨t.val, by simpa [h] using ht⟩
    have hsupp : ∀ i, g i = 0 → h i = 0 := fun i hi =>
      hzero i fun hT' => (Finset.mem_filter.mp hT').2.1 hi
    exact hj₀ (hg.2.2.2 h hker hne hsupp j₀ (hzero j₀ hj₀T))
  have hcr : N.det • gT = -(g j₀) • (N.adjugate *ᵥ y) := by
    calc N.det • gT = (N.adjugate * N) *ᵥ gT := by
          rw [adjugate_mul, smul_mulVec, one_mulVec]
      _ = N.adjugate *ᵥ (N *ᵥ gT) := (mulVec_mulVec _ _ _).symm
      _ = _ := by rw [hN, mulVec_smul]
  let v' : Move m := fun i =>
    if hi : i ∈ T then -(N.adjugate *ᵥ y) ⟨i, hi⟩ else if i = j₀ then N.det else 0
  have hrel : ∀ i, N.det * g i = g j₀ * v' i := by
    intro i
    by_cases hi : i ∈ T
    · have := congrFun hcr ⟨i, hi⟩
      simp only [Pi.smul_apply, smul_eq_mul, gT] at this
      simp only [v', hi, ↓reduceDIte]
      rw [this]
      ring
    · by_cases hij : i = j₀
      · subst hij
        simp [v', hi, mul_comm]
      · have : g i = 0 := by
          by_contra hgi
          exact hi (hmemT i hgi hij)
        simp [v', hi, hij, this]
  refine (natAbs_le_of_mul_eq hdet hg.2.2.1 hrel i).trans ?_
  -- Size of the Cramer vector
  set E : ℤ := ((gramMax M : ℕ) : ℤ) with hE
  have hE1 : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast one_le_gramMax (M := M)
  have hn : Fintype.card T ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simp)
  have hpow : E ^ Fintype.card T ≤ E ^ m := pow_le_pow_right₀ hE1 hn
  have hfac : ((Fintype.card T).factorial : ℤ) ≤ m.factorial := by
    exact_mod_cast Nat.factorial_le hn
  have hE0 : (0 : ℤ) ≤ E := by linarith
  have hNe : ∀ t u, |N t u| ≤ E := fun t u => by
    have e : N t u = ∑ r, M.A r t.val * M.A r u.val := rfl
    rw [e, hE]
    exact inner_le t.val u.val
  have hye : ∀ u, |y u| ≤ E := fun u => by
    have e : y u = ∑ r, M.A r u.val * M.A r j₀ := rfl
    rw [e, hE]
    exact inner_le u.val j₀
  have hdetle : ∀ A : Matrix T T ℤ, (∀ t u, |A t u| ≤ E) → |A.det| ≤ m.factorial * E ^ m := by
    intro A hA
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) hA
    rw [nsmul_eq_mul] at this
    refine this.trans (mul_le_mul hfac hpow (by positivity) (by positivity))
  have hadj : ∀ t u, |N.adjugate t u| ≤ m.factorial * E ^ m := by
    intro t u
    rw [adjugate_apply]
    refine hdetle _ fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp [hE1, hE0]
    · exact hNe k l
  have hmv : ∀ t, |(N.adjugate *ᵥ y) t| ≤ m * (m.factorial * E ^ m * E) := by
    intro t
    calc |(N.adjugate *ᵥ y) t| ≤ ∑ u, |N.adjugate t u * y u| := by
          simp only [mulVec, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : T, m.factorial * E ^ m * E := Finset.sum_le_sum fun u _ => by
          rw [abs_mul]
          exact mul_le_mul (hadj t u) (hye u) (abs_nonneg _) (by positivity)
      _ = (Fintype.card T : ℤ) * (m.factorial * E ^ m * E) := by simp
      _ ≤ m * (m.factorial * E ^ m * E) := by
          gcongr
  have hgoal : |v' i| ≤ (circuitBound M : ℤ) := by
    have hcb : (circuitBound M : ℤ) = (m + 1) * m.factorial * E ^ (m + 1) := by
      simp [circuitBound, hE]
    rw [hcb]
    have hE' : 0 ≤ (m.factorial : ℤ) * E ^ m := by positivity
    have hXE : (m.factorial : ℤ) * E ^ m ≤ m.factorial * E ^ m * E := le_mul_of_one_le_right hE' hE1
    have hXE0 : 0 ≤ (m.factorial : ℤ) * E ^ m * E := hE'.trans hXE
    have he : ((m : ℤ) + 1) * m.factorial * E ^ (m + 1) =
        ((m : ℤ) + 1) * (m.factorial * E ^ m * E) := by ring
    have hm : (m : ℤ) * (m.factorial * E ^ m * E) ≤ ((m : ℤ) + 1) * (m.factorial * E ^ m * E) :=
      mul_le_mul_of_nonneg_right (by linarith) hXE0
    have h1m : (m.factorial : ℤ) * E ^ m * E ≤ ((m : ℤ) + 1) * (m.factorial * E ^ m * E) :=
      le_mul_of_one_le_left hXE0 (by have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m; linarith)
    simp only [v']
    rw [he]
    split_ifs with h1 h2
    · rw [abs_neg]
      exact (hmv _).trans hm
    · exact (hdetle N hNe).trans (hXE.trans h1m)
    · simp only [abs_zero]
      positivity
  have : ((v' i).natAbs : ℤ) ≤ circuitBound M := by rw [Int.natCast_natAbs]; exact hgoal
  exact_mod_cast this

theorem dim_le {b : RHS s} (F : Face M b) : F.dim ≤ m :=
  (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans (by simp))

/-- Theorem C with the computable constant `bound M`. -/
theorem near_bound : Near M (bound M) := by
  intro w b F f y hy i
  have h1 : (1 : ℝ) ≤ bound M := by exact_mod_cast Nat.le_add_left 1 _
  rcases Nat.eq_zero_or_pos F.dim with h | h
  · rw [f.dim_zero h hy.1 i, sub_self, abs_zero]
    linarith
  · obtain ⟨c, hc⟩ := max_exists h
    obtain ⟨g, hg, k, hk⟩ := hc.2
    have hcle : c ≤ circuitBound M := hk ▸ circuit_le hg k
    have hle : F.dim * c < bound M :=
      Nat.lt_succ_of_le (Nat.mul_le_mul (dim_le F) hcle)
    calc |(y i : ℝ) - f.a i| < ((F.dim * c : ℕ) : ℝ) := proximity f hc hy i
      _ ≤ bound M := by exact_mod_cast hle.le

end Bound

/-! ## Every nonempty fiber has a mode -/

theorem exists_mode {M : Model s m} (w : Weights m) {b : RHS s} (h : (M.fiber b).Nonempty) :
    ∃ y, IsMode M w b y := by
  obtain ⟨y, hy, hmax⟩ := (M.fiber b).exists_max_image (q w) h
  exact ⟨y, hy, hmax⟩

theorem fiber_eq_empty_iff {M : Model s m} (w : Weights m) {b : RHS s} :
    M.fiber b = ∅ ↔ ∀ y, ¬IsMode M w b y := by
  constructor
  · intro h y hy
    have := hy.1
    rw [h] at this
    simp at this
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ := exists_mode w (Finset.nonempty_iff_ne_empty.mpr hne)
    exact h y hy

/-! ## Dimension zero: divisibility of the rational center (Section 9.1) -/

section Zero
variable (M : Model s m) (b : RHS s)

/-- The integer point of the rational center, if every denominator is one. -/
def zeroModes : Finset (Point m) :=
  if ∀ i, (M.center b i).den = 1 then {fun i => (M.center b i).num.toNat} else ∅

variable {M b}

theorem cast_feasible {p : Point m}
    (h : M.realFeasible b (fun i => ((p i : ℤ) : ℝ))) : p ∈ M.fiber b := by
  rw [Model.mem_fiber]
  funext k
  have := congrFun h.2 k
  have e : ((M.A.mulVec (fun i => (p i : ℤ)) k : ℤ) : ℝ) =
      (M.A.map Int.cast).mulVec (fun i => ((p i : ℤ) : ℝ)) k := by
    simp [Matrix.mulVec, dotProduct]
  exact_mod_cast e.trans this

theorem zeroModes_eq (F : Face M b) (h : F.dim = 0) : zeroModes M b = M.fiber b := by
  obtain ⟨hc, -, -⟩ := Model.center_spec F.vertices_nonempty
  have hfib : ∀ y ∈ M.fiber b, ∀ i, ((y i : ℚ) : ℝ) = (M.center b i : ℝ) := by
    intro y hy i
    have := congrFun (F.unique_of_dim_zero h (Model.real_of_mem hy) hc) i
    simpa using this
  unfold zeroModes
  split_ifs with hd
  · set p : Point m := fun i => (M.center b i).num.toNat
    have hp : ∀ i, ((p i : ℤ) : ℝ) = (M.center b i : ℝ) := by
      intro i
      have h0 : (0 : ℝ) ≤ (M.center b i : ℝ) := hc.1 i
      have h0' : 0 ≤ (M.center b i).num := Rat.num_nonneg.mpr (by exact_mod_cast h0)
      have he : (M.center b i) = ((M.center b i).num : ℚ) :=
        ((Rat.den_eq_one_iff _).mp (hd i)).symm
      simp only [p, Int.toNat_of_nonneg h0']
      rw [he]; simp
    have hpf : p ∈ M.fiber b := cast_feasible (by
      have : (fun i => ((p i : ℤ) : ℝ)) = fun i => (M.center b i : ℝ) := funext hp
      rw [this]; exact hc)
    ext y
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact hpf
    · intro hy
      funext i
      have := (hfib y hy i).trans (hp i).symm
      exact_mod_cast this
  · symm
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    have : M.center b i = ((y i : ℕ) : ℚ) := by exact_mod_cast (hfib y hy i).symm
    exact hi (by rw [this]; rfl)

/-- In dimension zero every integer point is a mode. -/
theorem isMode_iff_of_dim_zero {w : Weights m} (F : Face M b) (h : F.dim = 0) {y : Point m} :
    IsMode M w b y ↔ y ∈ M.fiber b := by
  refine ⟨fun hy => hy.1, fun hy => ⟨hy, fun z hz => le_of_eq (congrArg (q w) (funext fun i => ?_))⟩⟩
  have f := F.fit w
  have := (f.dim_zero h hz i).trans (f.dim_zero h hy i).symm
  exact_mod_cast this

end Zero

/-! ## Candidate boxes (Section 9.11) -/

section Box

/-- Integers within distance `R` of a unit cell `[j, j+1]` with `j ∈ J`, kept if nonnegative. -/
def axis (J : List ℤ) (R : ℕ) : Finset ℕ :=
  ((J.toFinset.biUnion fun j => Finset.Icc (j - R) (j + 1 + R)).filter (0 ≤ ·)).image Int.toNat

theorem mem_axis {J : List ℤ} {R : ℕ} {n : ℕ} :
    n ∈ axis J R ↔ ∃ j ∈ J, j - R ≤ n ∧ (n : ℤ) ≤ j + 1 + R := by
  simp only [axis, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨⟨j, hj, h1, h2⟩, hz⟩, rfl⟩
    exact ⟨j, hj, by rw [Int.toNat_of_nonneg hz]; exact h1, by rw [Int.toNat_of_nonneg hz]; exact h2⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨n, ⟨⟨j, hj, h1, h2⟩, Int.natCast_nonneg n⟩, by simp⟩

theorem card_axis_le (J : List ℤ) (R : ℕ) : (axis J R).card ≤ J.length * (2 * R + 2) := by
  unfold axis
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ j ∈ J.toFinset, (Finset.Icc (j - R) (j + 1 + R)).card
      = ∑ _j ∈ J.toFinset, (2 * R + 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.card_Icc]; omega
    _ = J.toFinset.card * (2 * R + 2) := by simp
    _ ≤ J.length * (2 * R + 2) := Nat.mul_le_mul_right _ (List.toFinset_card_le J)

/-- The union of all products of one widened cell per coordinate. -/
def box (J : Fin m → List ℤ) (R : ℕ) : Finset (Point m) :=
  Fintype.piFinset fun i => axis (J i) R

theorem mem_box {J : Fin m → List ℤ} {R : ℕ} {x : Point m} :
    x ∈ box J R ↔ ∀ i, ∃ j ∈ J i, j - R ≤ x i ∧ (x i : ℤ) ≤ j + 1 + R := by
  simp [box, Fintype.mem_piFinset, mem_axis]

/-- Constantly many candidates once the number of cells per axis is bounded. -/
theorem card_box_le {J : Fin m → List ℤ} {R d : ℕ} (hJ : ∀ i, (J i).length ≤ d) :
    (box J R).card ≤ (d * (2 * R + 2)) ^ m := by
  rw [box, Fintype.card_piFinset]
  calc ∏ i, (axis (J i) R).card ≤ ∏ _i : Fin m, d * (2 * R + 2) :=
        Finset.prod_le_prod fun i _ => (card_axis_le _ _).trans
          (Nat.mul_le_mul_right _ (hJ i))
    _ = (d * (2 * R + 2)) ^ m := by simp

/-- Candidate coordinates have length linear in the length of their cell endpoints. -/
theorem size_le {J : Fin m → List ℤ} {R : ℕ} {x : Point m} (hx : x ∈ box J R) (i : Fin m) :
    ∃ j ∈ J i, (x i).size ≤ j.natAbs.size + R + 1 := by
  obtain ⟨j, hj, -, h2⟩ := mem_box.mp hx i
  refine ⟨j, hj, Nat.size_le.mpr ?_⟩
  have h₁ : j.natAbs < 2 ^ j.natAbs.size := Nat.lt_size_self _
  have h₂ : R + 1 < 2 ^ (R + 1) := Nat.lt_two_pow_self
  have h₃ : x i ≤ j.natAbs + 1 + R := by omega
  rw [show j.natAbs.size + R + 1 = j.natAbs.size + (R + 1) by ring, pow_add]
  have : 1 ≤ 2 ^ j.natAbs.size := Nat.one_le_two_pow
  have h₄ : 2 ^ j.natAbs.size * (R + 2) ≤ 2 ^ j.natAbs.size * 2 ^ (R + 1) :=
    Nat.mul_le_mul_left _ h₂
  have h₅ : 2 ^ j.natAbs.size + (R + 1) ≤ 2 ^ j.natAbs.size * (R + 2) := by nlinarith
  omega

end Box

/-! ## Local certification over a move set (Sections 9.12–9.13) -/

section Certify

/-- Finite move sets between the Graver basis and the integer kernel. -/
structure MoveSet (M : Model s m) (G : Finset (Move m)) : Prop where
  kernel : ∀ g ∈ G, M.A.mulVec g = 0
  graver : graver M ⊆ G

/-- The Graver basis itself is an admissible move set; the hypothesis is never vacuous. -/
theorem moveSet_graver (M : Model s m) : MoveSet M (graver M) :=
  ⟨fun _ hg => graver_kernel hg, subset_rfl⟩

/-- A practical sufficient condition: every nonzero kernel vector dominates a member. -/
theorem MoveSet.of_dominates {M : Model s m} {G : Finset (Move m)}
    (hK : ∀ g ∈ G, M.A.mulVec g = 0 ∧ g ≠ 0)
    (hD : ∀ g : Move m, M.A.mulVec g = 0 → g ≠ 0 → ∃ h ∈ G, ConformalLe h g) : MoveSet M G := by
  refine ⟨fun g hg => (hK g hg).1, fun g hg => ?_⟩
  obtain ⟨hk, hne, hmin⟩ := mem_graver.mp hg
  obtain ⟨h, hG, hle⟩ := hD g hk hne
  rwa [← hmin h (hK h hG).1 (hK h hG).2 hle]

/-- Every feasible step from `x` within `G` has exact rational ratio at most one. -/
def certified (w : RatWeights m) (G : Finset (Move m)) (x : Point m) : Prop :=
  ∀ g ∈ G, stepFeasible x g → stepRatioRat w x g ≤ 1

instance (w : RatWeights m) (G : Finset (Move m)) (x : Point m) :
    Decidable (certified w G x) := by
  unfold certified; infer_instance

theorem certified_iff {M : Model s m} {G : Finset (Move m)} (hG : MoveSet M G)
    {w : RatWeights m} {b : RHS s} {x : Point m} (hx : x ∈ M.fiber b) :
    certified w G x ↔ IsMode M w.toReal b x := by
  constructor
  · intro h
    exact (isMode_iff_graver_stepRatioRat_le_one hx).mpr fun g hg hf => h g (hG.graver hg) hf
  · intro hy g hg hf
    have hmem := applyMove_mem_fiber hx (hG.kernel g hg) hf
    have hr := q_ratio_eq_stepRatio w.toReal hf
    rw [← stepRatioRat_cast] at hr
    have : (stepRatioRat w x g : ℝ) ≤ 1 := hr ▸ (div_le_one (q_pos _ x)).mpr (hy.2 _ hmem)
    exact_mod_cast this

end Certify

/-! ## Clearing denominators in the step test (Section 9.13) -/

section Cleared

/-- Numerator of a positive rational weight. -/
def wNum (w : ℚ) : ℕ := w.num.toNat

/-- Factor of one cell in the numerator of `q(x+g)/q(x)`, with `w = wNum w / w.den`. -/
def cellNum (w : ℚ) (x : ℕ) (d : ℤ) : ℕ :=
  if 0 ≤ d then wNum w ^ d.toNat
  else (∏ j ∈ Finset.range (-d).toNat, (x - j)) * w.den ^ (-d).toNat

/-- Factor of one cell in the denominator. -/
def cellDen (w : ℚ) (x : ℕ) (d : ℤ) : ℕ :=
  if 0 ≤ d then w.den ^ d.toNat * ∏ j ∈ Finset.range d.toNat, (x + j + 1)
  else wNum w ^ (-d).toNat

theorem wNum_pos {w : ℚ} (hw : 0 < w) : 0 < wNum w := by
  have := Rat.num_pos.mpr hw
  unfold wNum; omega

theorem wNum_cast {w : ℚ} (hw : 0 < w) : (wNum w : ℚ) / w.den = w := by
  have h := Rat.num_pos.mpr hw
  have : ((wNum w : ℕ) : ℤ) = w.num := by unfold wNum; omega
  rw [show (wNum w : ℚ) = ((wNum w : ℤ) : ℚ) by norm_cast, this, Rat.num_div_den]

theorem cellDen_pos {w : ℚ} (hw : 0 < w) (x : ℕ) (d : ℤ) : 0 < cellDen w x d := by
  unfold cellDen
  split_ifs
  · exact Nat.mul_pos (pow_pos w.den_pos _) (Finset.prod_pos fun j _ => by omega)
  · exact pow_pos (wNum_pos hw) _

theorem cellStepRatioRat_eq {w : ℚ} (hw : 0 < w) (x : ℕ) (d : ℤ) :
    cellStepRatioRat w x d = (cellNum w x d : ℚ) / cellDen w x d := by
  have hq : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_pos.ne'
  have hp : (wNum w : ℚ) ≠ 0 := by exact_mod_cast (wNum_pos hw).ne'
  conv_lhs => rw [← wNum_cast hw]
  unfold cellStepRatioRat cellNum cellDen
  split_ifs
  · have hP : (∏ j ∈ Finset.range d.toNat, ((x + j + 1 : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
    push_cast
    rw [div_pow]
    field_simp
  · push_cast
    rw [div_pow]
    field_simp

/-- The cleared numerator and denominator of the whole step. -/
def clearedNum (w : RatWeights m) (x : Point m) (g : Move m) : ℕ :=
  ∏ i, cellNum (w.val i) (x i) (g i)

def clearedDen (w : RatWeights m) (x : Point m) (g : Move m) : ℕ :=
  ∏ i, cellDen (w.val i) (x i) (g i)

theorem stepRatioRat_le_one_iff (w : RatWeights m) (x : Point m) (g : Move m) :
    stepRatioRat w x g ≤ 1 ↔ clearedNum w x g ≤ clearedDen w x g := by
  have hpos : (0 : ℚ) < clearedDen w x g := by
    exact_mod_cast Finset.prod_pos fun i _ => cellDen_pos (w.property i) (x i) (g i)
  have e : stepRatioRat w x g = (clearedNum w x g : ℚ) / clearedDen w x g := by
    unfold stepRatioRat clearedNum clearedDen
    push_cast
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => cellStepRatioRat_eq (w.property i) (x i) (g i)
  rw [e, div_le_one hpos]
  exact_mod_cast Iff.rfl

/-- The local test as a comparison of two natural numbers. -/
theorem certified_iff_cleared (w : RatWeights m) (G : Finset (Move m)) (x : Point m) :
    certified w G x ↔ ∀ g ∈ G, stepFeasible x g → clearedNum w x g ≤ clearedDen w x g := by
  unfold certified
  simp only [stepRatioRat_le_one_iff]

/-- With `X` above every weight numerator, denominator and `x + |d|`, each factor has at most
`2|d|` factors below `X`. -/
theorem cell_le {w : ℚ} {x X : ℕ} {d : ℤ} (hp : wNum w ≤ X) (hq : w.den ≤ X)
    (hx : x + d.natAbs ≤ X) :
    cellNum w x d ≤ X ^ (2 * d.natAbs) ∧ cellDen w x d ≤ X ^ (2 * d.natAbs) := by
  have hk : ∀ k : ℕ, ∀ f : ℕ → ℕ, (∀ j < k, f j ≤ X) → ∏ j ∈ Finset.range k, f j ≤ X ^ k :=
    fun k f hf => by
      simpa using Finset.prod_le_pow_card (Finset.range k) f X fun j hj =>
        hf j (Finset.mem_range.mp hj)
  have h2 : ∀ a b : ℕ, a ≤ X ^ d.natAbs → b ≤ X ^ d.natAbs → a * b ≤ X ^ (2 * d.natAbs) :=
    fun a b ha hb => by rw [two_mul, pow_add]; exact Nat.mul_le_mul ha hb
  have h1 : ∀ a : ℕ, a ≤ X ^ d.natAbs → a ≤ X ^ (2 * d.natAbs) := fun a ha => by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · subst h0
      rcases Nat.eq_zero_or_pos d.natAbs with hd | hd
      · simpa [hd] using ha
      · simp [Nat.pos_iff_ne_zero.mp hd] at ha ⊢; exact ha
    · exact ha.trans (Nat.pow_le_pow_right h0 (by omega))
  unfold cellNum cellDen
  split_ifs with hd
  · have e : d.toNat = d.natAbs := by omega
    rw [e]
    refine ⟨h1 _ (Nat.pow_le_pow_left hp _), h2 _ _ (Nat.pow_le_pow_left hq _) ?_⟩
    exact hk _ _ fun j hj => by omega
  · have e : (-d).toNat = d.natAbs := by omega
    rw [e]
    refine ⟨h2 _ _ (hk _ _ fun j hj => by omega) (Nat.pow_le_pow_left hq _),
      h1 _ (Nat.pow_le_pow_left hp _)⟩

/-- Total move length `‖g‖₁`; it is fixed once `G` is fixed. -/
def moveLength (g : Move m) : ℕ := ∑ i, (g i).natAbs

/-- Both compared integers have at most `2‖g‖₁ · size X + 1` bits. -/
theorem cleared_size {w : RatWeights m} {x : Point m} {g : Move m} {X : ℕ}
    (hp : ∀ i, wNum (w.val i) ≤ X) (hq : ∀ i, (w.val i).den ≤ X)
    (hx : ∀ i, x i + (g i).natAbs ≤ X) :
    (clearedNum w x g).size ≤ 2 * moveLength g * X.size + 1 ∧
    (clearedDen w x g).size ≤ 2 * moveLength g * X.size + 1 := by
  have hb : ∀ n : ℕ, n ≤ X ^ (2 * moveLength g) → n.size ≤ 2 * moveLength g * X.size + 1 :=
    fun n hn => Nat.size_le.mpr (by
      calc n ≤ X ^ (2 * moveLength g) := hn
        _ ≤ (2 ^ X.size) ^ (2 * moveLength g) := Nat.pow_le_pow_left (Nat.lt_size_self X).le _
        _ = 2 ^ (2 * moveLength g * X.size) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (2 * moveLength g * X.size + 1) := Nat.pow_lt_pow_succ (by norm_num))
  have hpow : X ^ (2 * moveLength g) = ∏ i, X ^ (2 * (g i).natAbs) := by
    rw [Finset.prod_pow_eq_pow_sum, moveLength, Finset.mul_sum]
  refine ⟨hb _ ?_, hb _ ?_⟩ <;> rw [hpow]
  · exact Finset.prod_le_prod fun i _ => (cell_le (hp i) (hq i) (hx i)).1
  · exact Finset.prod_le_prod fun i _ => (cell_le (hp i) (hq i) (hx i)).2

end Cleared

/-! ## Lengths of the compared integers on candidates -/

section CandidateSize

theorem size_add_le (a c : ℕ) : (2 ^ a + c).size ≤ a + 1 + c.size := by
  apply Nat.size_le.mpr
  have h1 : c < 2 ^ c.size := Nat.lt_size_self c
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ c.size := Nat.one_le_two_pow
  rw [pow_add, pow_add, pow_one]
  nlinarith

/-- On a candidate of the box, both sides of every step comparison have
`O(‖g‖₁ (K + R))` bits, where `K` bounds the bit length of the cell endpoints and `c` the
weights and the move entries. With `K = O(L)` from EXT-17 and fixed `G`, `w`, `R` this is O(L). -/
theorem box_cleared_size {J : Fin m → List ℤ} {R K : ℕ} {w : RatWeights m} {x : Point m}
    (hx : x ∈ box J R) (hK : ∀ i, ∀ j ∈ J i, j.natAbs.size ≤ K) (g : Move m) {c : ℕ}
    (hw : ∀ i, wNum (w.val i) ≤ c ∧ (w.val i).den ≤ c) (hg : ∀ i, (g i).natAbs ≤ c) :
    (clearedNum w x g).size ≤ 2 * moveLength g * (K + R + 2 + c.size) + 1 ∧
    (clearedDen w x g).size ≤ 2 * moveLength g * (K + R + 2 + c.size) + 1 := by
  set X := 2 ^ (K + R + 1) + c
  have hX : X.size ≤ K + R + 2 + c.size := (size_add_le _ _).trans (by omega)
  have hcX : c ≤ X := Nat.le_add_left _ _
  have hxX : ∀ i, x i + (g i).natAbs ≤ X := fun i => by
    obtain ⟨j, hj, hs⟩ := size_le hx i
    have : x i < 2 ^ (K + R + 1) := Nat.size_le.mp (hs.trans (by have := hK i j hj; omega))
    have := hg i
    omega
  obtain ⟨h1, h2⟩ := cleared_size (X := X) (fun i => (hw i).1.trans hcX)
    (fun i => (hw i).2.trans hcX) hxX
  have hm : 2 * moveLength g * X.size ≤ 2 * moveLength g * (K + R + 2 + c.size) :=
    Nat.mul_le_mul_left _ hX
  exact ⟨by omega, by omega⟩

end CandidateSize

/-! ## Duplicate removal on each axis -/

section Dedup

/-- Axis values in the order of the cells, with the repetitions caused by overlapping cells. -/
def axisRaw (J : List ℤ) (R : ℕ) : List ℕ :=
  J.flatMap fun j : ℤ =>
    ((List.range (2 * R + 2)).map fun k : ℕ => (j - R + k : ℤ)).filterMap fun z : ℤ =>
      if 0 ≤ z then some z.toNat else none

/-- The duplicate-free axis list scanned by the procedure. -/
def axisList (J : List ℤ) (R : ℕ) : List ℕ := (axisRaw J R).dedup

theorem mem_axisRaw {J : List ℤ} {R n : ℕ} :
    n ∈ axisRaw J R ↔ ∃ j ∈ J, j - R ≤ n ∧ (n : ℤ) ≤ j + 1 + R := by
  simp only [axisRaw, List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, z, ⟨k, hk, rfl⟩, hz⟩
    split_ifs at hz with h0
    · cases hz
      exact ⟨j, hj, by omega, by omega⟩
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j, hj, n, ⟨(n - (j - R)).toNat, by omega, by omega⟩, ?_⟩
    simp

theorem axisList_nodup (J : List ℤ) (R : ℕ) : (axisList J R).Nodup := List.nodup_dedup _

theorem axisList_toFinset (J : List ℤ) (R : ℕ) : (axisList J R).toFinset = axis J R := by
  ext n
  rw [List.mem_toFinset, axisList, List.mem_dedup, mem_axisRaw, mem_axis]

theorem axisRaw_length (J : List ℤ) (R : ℕ) : (axisRaw J R).length ≤ J.length * (2 * R + 2) := by
  unfold axisRaw
  rw [List.length_flatMap]
  have : ∀ j ∈ J, (((List.range (2 * R + 2)).map fun k : ℕ => (j - R + k : ℤ)).filterMap
      fun z : ℤ => if 0 ≤ z then some z.toNat else none).length ≤ 2 * R + 2 := fun j _ =>
    (List.length_filterMap_le _ _).trans (by simp)
  refine (List.sum_le_length_nsmul _ (2 * R + 2) fun n hn => ?_).trans (by simp)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
  exact this j hj

/-- Removing duplicates on an axis needs at most `(|J|(2R+2))²` equality tests of naturals,
each on numbers of the bit length given by `size_le`; the product of duplicate-free axes is
duplicate-free, so points need no further removal. -/
theorem dedup_tests (J : List ℤ) (R : ℕ) :
    (axisRaw J R).length ^ 2 ≤ (J.length * (2 * R + 2)) ^ 2 :=
  Nat.pow_le_pow_left (axisRaw_length J R) 2

end Dedup

/-! ## Positive dimension: boxes around coordinate roots -/

section Positive

/-- Interface for tickets 16 and EXT-17: integer unit cells covering each fitted coordinate. -/
structure RootCover (M : Model s m) (w : Weights m) where
  roots : RHS s → Fin m → List ℤ
  degree : ℕ
  length_le : ∀ b i, (roots b i).length ≤ degree
  covers : ∀ b (F : Face M b) (f : Fit F w), 0 < F.dim →
    ∀ i, ∃ j ∈ roots b i, (j : ℝ) ≤ f.a i ∧ f.a i ≤ j + 1

variable (M : Model s m) (w : RatWeights m) (G : Finset (Move m))

/-- Candidates in the widened boxes that satisfy `Ax = b` and the local test. -/
def boxModes (J : Fin m → List ℤ) (R : ℕ) (b : RHS s) : Finset (Point m) :=
  (box J R).filter fun x => M.A.mulVec (fun i => (x i : ℤ)) = b ∧ certified w G x

variable {M w G}

/-- Soundness needs no root cover: every surviving candidate is a mode. -/
theorem isMode_of_mem_boxModes (hG : MoveSet M G) {J : Fin m → List ℤ} {R : ℕ} {b : RHS s}
    {x : Point m} (hx : x ∈ boxModes M w G J R b) : IsMode M w.toReal b x := by
  obtain ⟨-, hf, hc⟩ := Finset.mem_filter.mp hx
  exact (certified_iff hG ((Model.mem_fiber M b).mpr hf)).mp hc

theorem mem_boxModes (hG : MoveSet M G) (C : RootCover M w.toReal) {R : ℕ}
    (hR : Near M R) {b : RHS s} (F : Face M b) (hF : 0 < F.dim) {x : Point m} :
    x ∈ boxModes M w G (C.roots b) R b ↔ IsMode M w.toReal b x := by
  unfold boxModes
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hf, hc⟩
    have hx : x ∈ M.fiber b := (Model.mem_fiber M b).mpr hf
    exact (certified_iff hG hx).mp hc
  · intro hy
    have hx := hy.1
    refine ⟨mem_box.mpr fun i => ?_, (Model.mem_fiber M b).mp hx, (certified_iff hG hx).mpr hy⟩
    let f := F.fit w.toReal
    obtain ⟨j, hj, h1, h2⟩ := C.covers b F f hF i
    have hn := abs_lt.mp (hR w.toReal b F f x hy i)
    refine ⟨j, hj, ?_, ?_⟩
    · have : ((j - R : ℤ) : ℝ) < ((x i : ℤ) : ℝ) := by push_cast; linarith
      exact (Int.cast_lt.mp this).le
    · have : (((x i : ℕ) : ℤ) : ℝ) < ((j + 1 + R : ℤ) : ℝ) := by push_cast; linarith
      exact (Int.cast_lt.mp this).le

end Positive

/-! ## The complete reference procedure (Proposition 9.1) -/

section Reference
variable (M : Model s m) (w : RatWeights m) (G : Finset (Move m))

open Classical in
/-- Face selection, then the r = 0 divisibility test or the boxes with local certification. -/
noncomputable def modes (roots : RHS s → Fin m → List ℤ) (R : ℕ) (b : RHS s) :
    Finset (Point m) :=
  if (M.vertices b).Nonempty then
    if dimOf M (M.active b) = 0 then zeroModes M b else boxModes M w G (roots b) R b
  else ∅

variable {M w G}

/-- Exactly the modes, ties included. -/
theorem mem_modes (hG : MoveSet M G) (C : RootCover M w.toReal) {R : ℕ} (hR : Near M R)
    (b : RHS s) {x : Point m} : x ∈ modes M w G C.roots R b ↔ IsMode M w.toReal b x := by
  unfold modes
  split_ifs with hv hd
  · let F := M.face b hv
    have h0 : F.dim = 0 := hd
    rw [zeroModes_eq F h0, isMode_iff_of_dim_zero F h0]
  · exact mem_boxModes hG C hR (M.face b hv) (Nat.pos_of_ne_zero hd)
  · have he : M.fiber b = ∅ := Model.fiber_empty_of_infeasible (Finset.not_nonempty_iff_eq_empty.mp hv)
    simp only [Finset.notMem_empty, false_iff]
    intro hy
    simpa [he] using hy.1

/-- The empty list certifies an empty fiber. -/
theorem modes_eq_empty (hG : MoveSet M G) (C : RootCover M w.toReal) {R : ℕ}
    (hR : Near M R) (b : RHS s) : modes M w G C.roots R b = ∅ ↔ M.fiber b = ∅ := by
  rw [fiber_eq_empty_iff w.toReal, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun y => not_congr (mem_modes hG C hR b)

variable (M w G) in
/-- A duplicate-free list of exactly the modes. -/
noncomputable def modeList (roots : RHS s → Fin m → List ℤ) (R : ℕ) (b : RHS s) :
    List (Point m) :=
  (modes M w G roots R b).toList

theorem modeList_spec (hG : MoveSet M G) (C : RootCover M w.toReal) {R : ℕ}
    (hR : Near M R) (b : RHS s) :
    (modeList M w G C.roots R b).Nodup ∧
    (∀ y, y ∈ modeList M w G C.roots R b ↔ IsMode M w.toReal b y) ∧
    (modeList M w G C.roots R b = [] ↔ M.fiber b = ∅) := by
  refine ⟨Finset.nodup_toList _, fun y => ?_, ?_⟩
  · rw [modeList, Finset.mem_toList, mem_modes hG C hR]
  · rw [modeList, Finset.toList_eq_nil, modes_eq_empty hG C hR]

/-- The candidate list is bounded by a constant fixed before `b`; so are the step tests. -/
theorem card_modes_le (C : RootCover M w.toReal) (R : ℕ) (b : RHS s) :
    (modes M w G C.roots R b).card ≤ 1 + (C.degree * (2 * R + 2)) ^ m := by
  unfold modes
  split_ifs
  · unfold zeroModes; split_ifs <;> simp
  · exact (Finset.card_filter_le _ _).trans ((card_box_le (C.length_le b)).trans (by omega))
  · simp

/-- Number of exact ratio evaluations: at most one per candidate and move. -/
theorem tests_le (C : RootCover M w.toReal) (R : ℕ) (b : RHS s) :
    (box (C.roots b) R).card * G.card ≤ (C.degree * (2 * R + 2)) ^ m * G.card :=
  Nat.mul_le_mul_right _ (card_box_le (C.length_le b))


/-- The encoded output is linear in `L`: constantly many points, each of length `O(L)`. -/
theorem output_length (hG : MoveSet M G) (C : RootCover M w.toReal) {R : ℕ} (hR : Near M R)
    (b : RHS s) :
    ((Code.point m).list.enc (modeList M w G C.roots R b)).length ≤
      (1 + (C.degree * (2 * R + 2)) ^ m) * (m * (2 * inputLength b + 1) + 1) + 1 := by
  rw [Code.length_list]
  have hy : ∀ y ∈ modeList M w G C.roots R b,
      ((Code.point m).enc y).length + 1 ≤ m * (2 * inputLength b + 1) + 1 := by
    intro y hy
    have hf := ((modeList_spec hG C hR b).2.1 y).mp hy
    have := M.length_output b ((Model.mem_fiber M b).mp hf.1)
    have e : ((Code.point m).option.enc (some y)).length = ((Code.point m).enc y).length + 1 := rfl
    omega
  have hsum := List.sum_le_length_nsmul _ _ (by
    intro n hn
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hn
    exact hy y hy')
  rw [List.length_map, smul_eq_mul] at hsum
  have hlen : (modeList M w G C.roots R b).length ≤ 1 + (C.degree * (2 * R + 2)) ^ m := by
    rw [modeList, Finset.length_toList]
    exact card_modes_le C R b
  have := Nat.mul_le_mul_right (m * (2 * inputLength b + 1) + 1) hlen
  omega

end Reference

/-! ## Root covers from fitted polynomials and EXT-17 -/

section Polys
open Roots

/-- What ticket 16 still has to deliver: for each coordinate of the face, a nonzero integer
polynomial of bounded degree and linear coefficient length that vanishes at the fit. -/
structure FitPolys (M : Model s m) (w : Weights m) where
  poly : RHS s → Fin m → List ℤ
  degree : ℕ
  nonzero : ∀ b i, realPoly (poly b i) ≠ 0
  /-- The degree bound handed to EXT-17 for this coordinate. -/
  deg : RHS s → Fin m → ℕ
  deg_le : ∀ b i, deg b i ≤ degree
  degree_le : ∀ b i, (realPoly (poly b i)).natDegree ≤ deg b i
  vanishes : ∀ b (F : Face M b) (f : Fit F w), 0 < F.dim →
    ∀ i ∈ F.I, (realPoly (poly b i)).eval (f.a i) = 0
  tau_le : ∃ K, ∀ b i, tau (poly b i) ≤ K * inputLength b

variable {M : Model s m} {w : Weights m}

/-- The cells of EXT-17 (`Fast.Thin.indices`, Sections 9.10–9.11) on the support, and the
forced zero elsewhere. -/
def FitPolys.roots (P : FitPolys M w) (b : RHS s) (i : Fin m) : List ℤ :=
  if i ∈ M.active b then Fast.Thin.indices (P.deg b i) (P.poly b i) else [0]

/-- Correctness of the EXT-17 cover turns fitted polynomials into a root cover. -/
def FitPolys.cover (P : FitPolys M w) : RootCover M w where
  roots := P.roots
  degree := max 1 P.degree
  length_le b i := by
    unfold FitPolys.roots
    split_ifs
    · exact (Fast.Thin.spec _ _ (P.nonzero b i) (P.degree_le b i)).2.1.trans
        ((P.degree_le b i).trans ((P.deg_le b i).trans (le_max_right _ _)))
    · simp
  covers b F f hF i := by
    unfold FitPolys.roots
    split_ifs with hi
    · have hi' : i ∈ F.I := (Model.face_unique F) ▸ hi
      obtain ⟨j, hj, h1, h2⟩ := (Fast.Thin.spec _ _ (P.nonzero b i) (P.degree_le b i)).2.2.2.2 _
        (P.vanishes b F f hF i hi')
      exact ⟨j, hj, h1.le, h2⟩
    · have hi' : i ∉ F.I := (Model.face_unique F) ▸ hi
      rw [f.zero_off hi']
      simp

theorem FitPolys.roots_eq (P : FitPolys M w) : P.cover.roots = P.roots := rfl

/-- The lists have no duplicates (EXT-17 removes them). -/
theorem FitPolys.roots_nodup (P : FitPolys M w) (b : RHS s) (i : Fin m) : (P.roots b i).Nodup := by
  unfold FitPolys.roots
  split_ifs
  · exact (Fast.Thin.spec _ _ (P.nonzero b i) (P.degree_le b i)).1
  · simp

/-- Each retained left endpoint has signed length at most `τ + 3`, hence O(L). -/
theorem FitPolys.bits_le (P : FitPolys M w) :
    ∃ K, ∀ b i, ∀ j ∈ P.roots b i, (intBits j).length ≤ K * inputLength b + 3 := by
  obtain ⟨K, hK⟩ := P.tau_le
  refine ⟨K, fun b i j hj => ?_⟩
  unfold FitPolys.roots at hj
  split_ifs at hj
  · have := Fast.Thin.bits _ _ (P.nonzero b i) j hj
    have := hK b i
    omega
  · simp at hj
    subst hj
    simp [length_intBits]

/-- The machine of EXT-17 (`Fast.Thin.full_spec`): one fixed command per degree bound returns the
encoded list `P.roots` on the support coordinates in `soft(τ)` steps. -/
theorem FitPolys.roots_program (P : FitPolys M w) (d : ℕ) :
    ∃ (c : Cmd) (B : Budget), ∀ b i, i ∈ M.active b → P.deg b i = d →
      ∃ t : ℕ, (t : ℝ) ≤ B.soft (tau (P.poly b i)) ∧
        (c.toRun (Fast.Machine.input d (P.poly b i)) (Code.list signedCode)).leaf [] =
          some ⟨P.roots b i, t, 0⟩ := by
  obtain ⟨B, hB⟩ := Fast.Thin.program_runs d
  refine ⟨Fast.Thin.program d, B, fun b i hi hd => ?_⟩
  subst hd
  obtain ⟨T, hT, hr⟩ := hB (P.poly b i) (P.nonzero b i)
  obtain ⟨t, ht, hleaf⟩ := hr.leaf (E := Code.list signedCode)
    (x := Fast.Thin.indices (P.deg b i) (P.poly b i)) (Function.update_self ..)
  have e : P.roots b i = Fast.Thin.indices (P.deg b i) (P.poly b i) := by
    simp [FitPolys.roots, hi]
  exact ⟨t, (Nat.cast_le.mpr ht).trans hT, by rw [e]; exact hleaf⟩

end Polys

/-! ## Fitted polynomials from ticket 16 (`ElimCost.fitPolynomial`) -/

section FromElim
open Roots Polynomial Circuits

/-- Ticket 16 per support `I` and local index `j`, with the machine data forgotten. -/
theorem elim_poly (M : Model s m) (w : RatWeights m) (I : Finset (Fin m)) (j : Fin I.card) :
    ∃ (D H : ℕ) (Q : RHS s → Polynomial ℤ), (∀ b, Q b ≠ 0 ∧ (Q b).natDegree ≤ D ∧
      (∀ F : Face M b, F.I = I → ∀ f : Fit F w.toReal, aeval (f.a (listed I j)) (Q b) = 0) ∧
      ∀ d : Fin (D + 1), (intBits ((Q b).coeff d.val)).length ≤ H * inputLength b) ∧
    ∃ (p : Cmd) (k : ℕ) (B : Budget), ∀ b, ∃ (t : ℕ) (σ : Cmd.Store),
      (t : ℝ) ≤ B.soft (inputLength b) ∧
      Cmd.Runs p (load b) t
        (Function.update σ k ((Code.list signedCode).enc (Fast.Port.roots D (Q b)))) := by
  obtain ⟨D, H, c, out, budget, _hi, h⟩ :=
    ElimCost.fitPolynomial (Classical.choice (FitSystem.basis_exists M I)) w j
  choose Q T σ hq _ hd hv hT hr hc using h
  obtain ⟨p, k, B, _, hp⟩ := Fast.Port.compose s D H c out budget
  refine ⟨D, H, Q, fun b => ⟨hq b, hd b, fun F hF f => (hv b hF f).2, fun d => (hc b d).2⟩,
    p, k, B, fun b => ?_⟩
  obtain ⟨t, ht, hrun⟩ := hp b (Q b) (T b) (σ b) (hq b) (hd b) (hT b) (hr b) (hc b)
  exact ⟨t, σ b, ht, hrun⟩

theorem one_le_inputLength (M : Model s m) (b : RHS s) : 1 ≤ inputLength b := by
  unfold inputLength
  exact le_trans (by omega) (Finset.single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ M.total))

variable (M : Model s m) (w : RatWeights m)

noncomputable def elimD (I : Finset (Fin m)) (j : Fin I.card) : ℕ := (elim_poly M w I j).choose
noncomputable def elimH (I : Finset (Fin m)) (j : Fin I.card) : ℕ :=
  (elim_poly M w I j).choose_spec.choose
noncomputable def elimQ (I : Finset (Fin m)) (j : Fin I.card) : RHS s → Polynomial ℤ :=
  (elim_poly M w I j).choose_spec.choose_spec.choose

theorem elimQ_spec (I : Finset (Fin m)) (j : Fin I.card) (b : RHS s) :
    elimQ M w I j b ≠ 0 ∧ (elimQ M w I j b).natDegree ≤ elimD M w I j ∧
      (∀ F : Face M b, F.I = I → ∀ f : Fit F w.toReal,
        aeval (f.a (listed I j)) (elimQ M w I j b) = 0) ∧
      ∀ d : Fin (elimD M w I j + 1),
        (intBits ((elimQ M w I j b).coeff d.val)).length ≤ elimH M w I j * inputLength b :=
  (elim_poly M w I j).choose_spec.choose_spec.choose_spec.1 b

/-- The command of tickets 16 and EXT-17 for support `I` and local index `j`: from `load b` it
writes the encoded root list of `elimQ` to register `k` in `soft(L)` steps. -/
theorem elim_machine (I : Finset (Fin m)) (j : Fin I.card) :
    ∃ (p : Cmd) (k : ℕ) (B : Budget), ∀ b, ∃ (t : ℕ) (σ : Cmd.Store),
      (t : ℝ) ≤ B.soft (inputLength b) ∧
      Cmd.Runs p (load b) t (Function.update σ k
        ((Code.list signedCode).enc (Fast.Port.roots (elimD M w I j) (elimQ M w I j b)))) :=
  (elim_poly M w I j).choose_spec.choose_spec.choose_spec.2

/-- Uniform degree and coefficient-length constants over all supports. -/
noncomputable def elimDeg : ℕ := Finset.univ.sup fun I : Finset (Fin m) =>
  Finset.univ.sup fun j : Fin I.card => elimD M w I j
noncomputable def elimLen : ℕ := Finset.univ.sup fun I : Finset (Fin m) =>
  Finset.univ.sup fun j : Fin I.card => elimH M w I j

theorem elimD_le (I : Finset (Fin m)) (j : Fin I.card) : elimD M w I j ≤ elimDeg M w :=
  (Finset.le_sup (f := fun j : Fin I.card => elimD M w I j) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun I : Finset (Fin m) => Finset.univ.sup fun j : Fin I.card =>
      elimD M w I j) (Finset.mem_univ I))

theorem elimH_le (I : Finset (Fin m)) (j : Fin I.card) : elimH M w I j ≤ elimLen M w :=
  (Finset.le_sup (f := fun j : Fin I.card => elimH M w I j) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun I : Finset (Fin m) => Finset.univ.sup fun j : Fin I.card =>
      elimH M w I j) (Finset.mem_univ I))

open Classical in
/-- Local index of coordinate `i` in the active support. -/
noncomputable def elimIdx (b : RHS s) (i : Fin m) (hi : i ∈ M.active b) : Fin (M.active b).card :=
  (listed_surj hi).choose

open Classical in
/-- The polynomial of coordinate `i`: ticket 16 for the active support; the constant `1` off
the support. -/
noncomputable def elimPoly (b : RHS s) (i : Fin m) : Polynomial ℤ :=
  if hi : i ∈ M.active b then elimQ M w (M.active b) (elimIdx M b i hi) b else 1

open Classical in
/-- Its degree bound, the constant `D` of ticket 16. -/
noncomputable def elimDegAt (b : RHS s) (i : Fin m) : ℕ :=
  if hi : i ∈ M.active b then elimD M w (M.active b) (elimIdx M b i hi) else 0

theorem elimPoly_spec (b : RHS s) (i : Fin m) :
    elimPoly M w b i ≠ 0 ∧ (elimPoly M w b i).natDegree ≤ elimDegAt M w b i ∧
    elimDegAt M w b i ≤ elimDeg M w ∧
    (∀ d : Fin (elimDegAt M w b i + 1),
      (intBits ((elimPoly M w b i).coeff d.val)).length ≤ (elimLen M w + 2) * inputLength b) ∧
    ∀ (F : Face M b) (f : Fit F w.toReal), i ∈ F.I → aeval (f.a i) (elimPoly M w b i) = 0 := by
  have hL := one_le_inputLength M b
  unfold elimPoly elimDegAt
  split_ifs with hi
  · set j := elimIdx M b i hi
    obtain ⟨hq, hd, hv, hc⟩ := elimQ_spec M w (M.active b) j b
    have hD := elimD_le M w (M.active b) j
    have hH := elimH_le M w (M.active b) j
    refine ⟨hq, hd, hD, fun d => ?_, fun F f hF => ?_⟩
    · have hd' : d.val < elimD M w (M.active b) j + 1 := by
        have := d.isLt; simp only [hi, ↓reduceDIte] at this; exact this
      exact (hc ⟨d.val, hd'⟩).trans (Nat.mul_le_mul_right _ (by omega))
    · have := hv F (Model.face_unique F) f
      rwa [show listed (M.active b) j = i from (listed_surj hi).choose_spec] at this
  · refine ⟨one_ne_zero, by simp, Nat.zero_le _, fun d => ?_, fun F f hF => ?_⟩
    · have : (intBits ((1 : Polynomial ℤ).coeff d.val)).length ≤ 2 := by
        rw [coeff_one]; split <;> decide
      nlinarith
    · exact absurd ((Model.face_unique F) ▸ hF) hi

/-- `FitPolys` from tickets 14 and 16: the hypothesis of the positive-dimensional case is
discharged. -/
noncomputable def elimFitPolys : FitPolys M w.toReal where
  poly b i := Fast.Port.coefficients (elimDegAt M w b i) (elimPoly M w b i)
  degree := elimDeg M w
  deg := elimDegAt M w
  deg_le b i := (elimPoly_spec M w b i).2.2.1
  nonzero b i := (Fast.Port.coefficients_spec _ _ (elimPoly_spec M w b i).1
    (elimPoly_spec M w b i).2.1).1
  degree_le b i := by
    rw [(Fast.Port.coefficients_spec _ _ (elimPoly_spec M w b i).1
      (elimPoly_spec M w b i).2.1).2]
    exact (elimPoly_spec M w b i).2.1
  vanishes b F f _ i hi := by
    rw [Fast.Port.coefficients_real _ _ (elimPoly_spec M w b i).2.1, eval_map, ← aeval_def]
    exact (elimPoly_spec M w b i).2.2.2.2 F f hi
  tau_le := ⟨elimLen M w + 2, fun b i =>
    Fast.Port.coefficients_tau _ _ _ (elimPoly_spec M w b i).2.2.2.1⟩

/-- On the support, the lists of `elimFitPolys` are those computed by `elim_machine` for the
active support and the local index of the coordinate. -/
theorem elim_roots_eq (b : RHS s) (i : Fin m) (hi : i ∈ M.active b) :
    (elimFitPolys M w).roots b i =
      Fast.Port.roots (elimD M w (M.active b) (elimIdx M b i hi))
        (elimQ M w (M.active b) (elimIdx M b i hi) b) := by
  simp [FitPolys.roots, elimFitPolys, elimDegAt, elimPoly, hi, Fast.Port.roots]

/-- Proposition 9.1 at the reference level with no remaining hypothesis: the classical
procedure with the cover of tickets 16 and EXT-17 and the computable radius returns exactly
the modes. -/
theorem mem_elimModes (b : RHS s) {x : Point m} :
    x ∈ modes M w (graver M) (elimFitPolys M w).roots (bound M) b ↔ IsMode M w.toReal b x :=
  mem_modes (moveSet_graver M) (elimFitPolys M w).cover near_bound b

end FromElim


/-! ## Machine layer I: straight-line programs on signed registers

Register `k` holds `intBits` of the `k`-th value; every operation writes a new top register.
Addition and subtraction are the proved linear routines of 05/EXT-08; multiplication is the
`FastMultiply` interface of EXT-07/EXT-08 (still a hypothesis there). -/

namespace Prog
open Division

inductive Op where
  | lit (z : ℤ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

def Op.eval (v : List ℤ) : Op → ℤ
  | .lit z => z
  | .add i j => v.getD i 0 + v.getD j 0
  | .sub i j => v.getD i 0 - v.getD j 0
  | .mul i j => v.getD i 0 * v.getD j 0

def Op.Valid (n : ℕ) : Op → Prop
  | .lit _ => True
  | .add i j => i < n ∧ j < n
  | .sub i j => i < n ∧ j < n
  | .mul i j => i < n ∧ j < n

/-- Values after running the operations. -/
def run (v : List ℤ) : List Op → List ℤ
  | [] => v
  | o :: os => run (v ++ [o.eval v]) os

def Valid (n : ℕ) : List Op → Prop
  | [] => True
  | o :: os => o.Valid n ∧ Valid (n + 1) os

/-- Write a fixed word on an empty register. -/
def pushLit (d : ℕ) : List Bool → Cmd
  | [] => .skip
  | a :: l => pushLit d l ;; .push d a

theorem pushLit_runs (d : ℕ) : ∀ (l : List Bool) (σ : Cmd.Store),
    Cmd.Runs (pushLit d l) σ l.length (Function.update σ d (l ++ σ d))
  | [], σ => by simpa [pushLit] using Cmd.Runs.skip (σ := σ)
  | a :: l, σ => by
    have h := (pushLit_runs d l σ).seq (Cmd.Runs.push (r := d) (a := a))
    simpa [pushLit, Function.update_idem] using h

def Op.cmd (M : FastMultiply) (d : ℕ) : Op → Cmd
  | .lit z => pushLit d (intBits z)
  | .add i j => wordCall (Multiply.Stack.arithCmd false) i j d
  | .sub i j => wordCall (Multiply.Stack.arithCmd true) i j d
  | .mul i j => M.call i j d

def compile (M : FastMultiply) : ℕ → List Op → Cmd
  | _, [] => .skip
  | d, o :: os => o.cmd M d ;; compile M (d + 1) os

/-- Registers below `v.length` hold the values, all others are empty. -/
def Slots (σ : Cmd.Store) (v : List ℤ) : Prop :=
  (∀ k (h : k < v.length), σ k = intBits v[k]) ∧ ∀ r, v.length ≤ r → σ r = []

theorem Slots.get {σ : Cmd.Store} {v : List ℤ} (h : Slots σ v) {k : ℕ} (hk : k < v.length) :
    σ k = intBits (v.getD k 0) := by
  rw [h.1 k hk, List.getD_eq_getElem _ _ hk]

theorem Slots.push {σ : Cmd.Store} {v : List ℤ} (h : Slots σ v) (z : ℤ) :
    Slots (Function.update σ v.length (intBits z)) (v ++ [z]) := by
  refine ⟨fun k hk => ?_, fun r hr => ?_⟩
  · rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k v.length with hk' | hk'
    · rw [Function.update_of_ne hk'.ne, h.1 k hk', List.getElem_append_left hk']
    · have : k = v.length := by omega
      subst this
      simp
  · rw [List.length_append, List.length_singleton] at hr
    rw [Function.update_of_ne (by omega), h.2 r (by omega)]

/-- A uniform time function and budget for multiplication calls. -/
theorem mul_cost (M : FastMultiply) : ∃ (U : ℤ × ℤ → ℕ) (B : Budget),
    (∀ (p : ℤ × ℤ) (σ : Cmd.Store) (i j d : ℕ), i < d → j < d → σ i = intBits p.1 →
      σ j = intBits p.2 → (∀ r, d ≤ r → σ r = []) →
      Cmd.Runs (M.call i j d) σ (U p) (Function.update σ d (intBits (p.1 * p.2)))) ∧
    ∀ p, (U p : ℝ) ≤ B.soft (argLength p) := by
  obtain ⟨T, cost, runs⟩ := Cmd.affordable_iff.mp M.clean_affordable
  obtain ⟨D, hd⟩ := cost.to_soft (by intro i; simp only [argLength, length_intBits]; omega)
  exact ⟨fun p => 9 * argLength p + 4 + T p, _,
    fun p σ i j d hi hj hx hy hz => M.call_runs p _ (runs p) σ i j d hi hj hx hy hz,
    copy_bound T D hd⟩

def Op.time (U : ℤ × ℤ → ℕ) (v : List ℤ) : Op → ℕ
  | .lit z => (intBits z).length
  | .add i j => 235 * argLength (v.getD i 0, v.getD j 0) + 230
  | .sub i j => 235 * argLength (v.getD i 0, v.getD j 0) + 230
  | .mul i j => U (v.getD i 0, v.getD j 0)

def time (U : ℤ × ℤ → ℕ) (v : List ℤ) : List Op → ℕ
  | [] => 0
  | o :: os => o.time U v + time U (v ++ [o.eval v]) os

section
variable {M : FastMultiply} {U : ℤ × ℤ → ℕ}
  (hU : ∀ (p : ℤ × ℤ) (σ : Cmd.Store) (i j d : ℕ), i < d → j < d → σ i = intBits p.1 →
      σ j = intBits p.2 → (∀ r, d ≤ r → σ r = []) →
      Cmd.Runs (M.call i j d) σ (U p) (Function.update σ d (intBits (p.1 * p.2))))
include hU

theorem op_runs {σ : Cmd.Store} {v : List ℤ} (h : Slots σ v) {o : Op} (ho : o.Valid v.length) :
    Cmd.Runs (o.cmd M v.length) σ (o.time U v)
      (Function.update σ v.length (intBits (o.eval v))) := by
  have hz : ∀ r, v.length ≤ r → σ r = [] := h.2
  cases o with
  | lit z =>
    have := pushLit_runs v.length (intBits z) σ
    rwa [hz _ le_rfl, List.append_nil] at this
  | add i j =>
    have := arith_call false (v.getD i 0) (v.getD j 0) σ i j v.length ho.1 ho.2
      (h.get ho.1) (h.get ho.2) hz
    simpa [Op.cmd, Op.time, Op.eval] using this
  | sub i j =>
    have := arith_call true (v.getD i 0) (v.getD j 0) σ i j v.length ho.1 ho.2
      (h.get ho.1) (h.get ho.2) hz
    simpa [Op.cmd, Op.time, Op.eval] using this
  | mul i j =>
    exact hU (v.getD i 0, v.getD j 0) σ i j v.length ho.1 ho.2 (h.get ho.1) (h.get ho.2) hz

/-- Correctness of the compiled program. -/
theorem compile_runs : ∀ (os : List Op) {σ : Cmd.Store} {v : List ℤ}, Slots σ v →
    Valid v.length os → ∃ τ, Cmd.Runs (compile M v.length os) σ (time U v os) τ ∧
      Slots τ (run v os)
  | [], σ, v, h, _ => ⟨σ, Cmd.Runs.skip, h⟩
  | o :: os, σ, v, h, hv => by
    have h1 := op_runs hU h hv.1
    have hs := h.push (o.eval v)
    have hv' : Valid (v ++ [o.eval v]).length os := by simpa using hv.2
    obtain ⟨τ, h2, hτ⟩ := compile_runs os hs hv'
    rw [List.length_append, List.length_singleton] at h2
    exact ⟨τ, h1.seq h2, hτ⟩
end

theorem mem_run : ∀ (os : List Op) {v : List ℤ} {z : ℤ}, z ∈ v → z ∈ run v os
  | [], _, _, h => h
  | _ :: os, _, _, h => mem_run os (List.mem_append_left _ h)

theorem run_append : ∀ (os os' : List Op) (v : List ℤ), run v (os ++ os') = run (run v os) os'
  | [], _, _ => rfl
  | _ :: os, os', _ => run_append os os' _

theorem length_run : ∀ (os : List Op) (v : List ℤ), (run v os).length = v.length + os.length
  | [], _ => rfl
  | _ :: os, v => by rw [run, length_run os]; simp; omega

theorem valid_append : ∀ (os os' : List Op) (n : ℕ),
    Valid n os → Valid (n + os.length) os' → Valid n (os ++ os')
  | [], _, _, _, h => by simpa using h
  | _ :: os, os', n, h, h' => by
    refine ⟨h.1, valid_append os os' (n + 1) h.2 ?_⟩
    rw [List.length_cons] at h'
    rwa [show n + 1 + os.length = n + (os.length + 1) by omega]

theorem getD_size {v : List ℤ} {ℓ : ℕ} (hv : ∀ z ∈ v, z.natAbs.size ≤ ℓ) (i : ℕ) :
    (v.getD i 0).natAbs.size ≤ ℓ := by
  rcases Nat.lt_or_ge i v.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact hv _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; simp

theorem argLength_le {x y : ℤ} {ℓ : ℕ} (hx : x.natAbs.size ≤ ℓ) (hy : y.natAbs.size ≤ ℓ) :
    argLength (x, y) ≤ 2 * ℓ + 4 := by
  simp only [argLength, length_intBits]; omega

/-- Each operation costs at most one multiplication call or `471ℓ + 1171` steps. -/
theorem time_le {U : ℤ × ℤ → ℕ} {B : Budget} (hB : ∀ p, (U p : ℝ) ≤ B.soft (argLength p))
    {ℓ : ℕ} : ∀ (os : List Op) (v : List ℤ), (∀ z ∈ run v os, z.natAbs.size ≤ ℓ) →
    (time U v os : ℝ) ≤ os.length * (B.soft (2 * ℓ + 4) + (471 * ℓ + 1171))
  | [], _, _ => by simp [time]
  | o :: os, v, hv => by
    have hv' : ∀ z ∈ v, z.natAbs.size ≤ ℓ := fun z hz => hv z (mem_run (o :: os) hz)
    have he : (o.eval v).natAbs.size ≤ ℓ :=
      hv _ (mem_run os (List.mem_append_right _ (List.mem_singleton_self _)))
    have ih := time_le hB os (v ++ [o.eval v]) hv
    have hsoft := B.soft_nonneg (2 * ℓ + 4)
    have hop : (o.time U v : ℝ) ≤ B.soft (2 * ℓ + 4) + (471 * ℓ + 1171) := by
      cases o with
      | lit z =>
        have : (intBits z).length ≤ ℓ + 2 := by
          simp only [Op.eval] at he; rw [length_intBits]; omega
        simp only [Op.time]
        have : ((intBits z).length : ℝ) ≤ ℓ + 2 := by exact_mod_cast this
        linarith
      | add i j =>
        have := argLength_le (getD_size hv' i) (getD_size hv' j)
        simp only [Op.time]
        have : ((235 * argLength (v.getD i 0, v.getD j 0) + 230 : ℕ) : ℝ) ≤ 470 * ℓ + 1170 := by
          exact_mod_cast (by omega : 235 * argLength (v.getD i 0, v.getD j 0) + 230 ≤ 470 * ℓ + 1170)
        linarith
      | sub i j =>
        have := argLength_le (getD_size hv' i) (getD_size hv' j)
        simp only [Op.time]
        have : ((235 * argLength (v.getD i 0, v.getD j 0) + 230 : ℕ) : ℝ) ≤ 470 * ℓ + 1170 := by
          exact_mod_cast (by omega : 235 * argLength (v.getD i 0, v.getD j 0) + 230 ≤ 470 * ℓ + 1170)
        linarith
      | mul i j =>
        simp only [Op.time]
        have := (hB _).trans (B.soft_mono (argLength_le (getD_size hv' i) (getD_size hv' j)))
        have : (0 : ℝ) ≤ 471 * ℓ + 1171 := by positivity
        linarith
    simp only [time, List.length_cons]
    push_cast
    nlinarith

end Prog


/-! ## Machine layer II: products of factors and the cleared step test -/

namespace Prog

/-- A factor of a product: a constant, or an input register plus/minus a constant. -/
inductive Term where
  | const (c : ℕ)
  | plus (i c : ℕ)
  | minus (i c : ℕ)

def Term.value (x : ℕ → ℤ) : Term → ℤ
  | .const c => c
  | .plus i c => x i + c
  | .minus i c => x i - c

def Term.index : Term → ℕ
  | .const _ => 0
  | .plus i _ => i
  | .minus i _ => i

/-- Multiply the accumulator at `acc` by every factor; `n` is the current number of values. -/
def prodOps (acc n : ℕ) : List Term → List Op
  | [] => []
  | .const c :: ts => [.lit c, .mul acc n] ++ prodOps (n + 1) (n + 2) ts
  | .plus i c :: ts => [.lit c, .add i n, .mul acc (n + 1)] ++ prodOps (n + 2) (n + 3) ts
  | .minus i c :: ts => [.lit c, .sub i n, .mul acc (n + 1)] ++ prodOps (n + 2) (n + 3) ts

/-- Index of the final accumulator. -/
def prodIdx (acc n : ℕ) : List Term → ℕ
  | [] => acc
  | .const _ :: ts => prodIdx (n + 1) (n + 2) ts
  | .plus _ _ :: ts => prodIdx (n + 2) (n + 3) ts
  | .minus _ _ :: ts => prodIdx (n + 2) (n + 3) ts

theorem getD_push (v : List ℤ) (z : ℤ) {i : ℕ} (h : i < v.length) :
    (v ++ [z]).getD i 0 = v.getD i 0 := List.getD_append _ _ _ _ h

theorem getD_last (v : List ℤ) (z : ℤ) : (v ++ [z]).getD v.length 0 = z := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

/-- Correctness, validity and the index of the product program. -/
theorem prod_spec (x : ℕ → ℤ) (m : ℕ) : ∀ (ts : List Term) (v : List ℤ) (acc : ℕ),
    acc < v.length → m ≤ v.length → (∀ i < m, v.getD i 0 = x i) → (∀ t ∈ ts, t.index < m) →
    Valid v.length (prodOps acc v.length ts) ∧
    prodIdx acc v.length ts < (run v (prodOps acc v.length ts)).length ∧
    (run v (prodOps acc v.length ts)).getD (prodIdx acc v.length ts) 0 =
      v.getD acc 0 * (ts.map (Term.value x)).prod
  | [], v, acc, ha, _, _, _ => ⟨trivial, by simpa [prodIdx, prodOps, run] using ha, by
      simp [prodIdx, prodOps, run]⟩
  | .const c :: ts, v, acc, ha, hm, hx, hts => by
    set v₁ := v ++ [(c : ℤ)]
    set v₂ := v₁ ++ [v₁.getD acc 0 * v₁.getD v.length 0]
    have hl₂ : v₂.length = v.length + 2 := by simp [v₂, v₁]
    have hx₂ : ∀ i < m, v₂.getD i 0 = x i := fun i hi => by
      rw [getD_push _ _ (by simp [v₁]; omega), getD_push _ _ (by omega), hx i hi]
    have ih := prod_spec x m ts v₂ (v.length + 1) (by omega) (by omega) hx₂
      (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    rw [hl₂] at ih
    have hacc : v₂.getD (v.length + 1) 0 = v.getD acc 0 * c := by
      have : v₂.getD (v.length + 1) 0 = v₁.getD acc 0 * v₁.getD v.length 0 := by
        have := getD_last v₁ (v₁.getD acc 0 * v₁.getD v.length 0)
        change v₂.getD v₁.length 0 = _ at this
        simpa only [v₁, List.length_append, List.length_singleton] using this
      rw [this, getD_push _ _ ha, getD_last]
    have hrun : run v (prodOps acc v.length (.const c :: ts)) =
        run v₂ (prodOps (v.length + 1) (v.length + 2) ts) := by
      simp [prodOps, run, Op.eval, v₂, v₁]
    refine ⟨⟨trivial, ⟨by omega, by omega⟩, ?_⟩, ?_, ?_⟩
    · simpa [hl₂, v₂, v₁, Nat.add_assoc] using ih.1
    · simpa [prodIdx, hrun] using ih.2.1
    · rw [show prodIdx acc v.length (.const c :: ts) = prodIdx (v.length + 1) (v.length + 2) ts
        from rfl, hrun, ih.2.2, hacc]
      simp [Term.value, mul_assoc]
  | .plus i c :: ts, v, acc, ha, hm, hx, hts => by
    have hi : i < m := hts _ (List.mem_cons_self ..)
    set v₁ := v ++ [(c : ℤ)]
    set v₂ := v₁ ++ [v₁.getD i 0 + v₁.getD v.length 0]
    set v₃ := v₂ ++ [v₂.getD acc 0 * v₂.getD (v.length + 1) 0]
    have hl₃ : v₃.length = v.length + 3 := by simp [v₃, v₂, v₁]
    have hx₃ : ∀ k < m, v₃.getD k 0 = x k := fun k hk => by
      rw [getD_push _ _ (by simp [v₂, v₁]; omega), getD_push _ _ (by simp [v₁]; omega),
        getD_push _ _ (by omega), hx k hk]
    have ih := prod_spec x m ts v₃ (v.length + 2) (by omega) (by omega) hx₃
      (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    rw [hl₃] at ih
    have h₂ : v₂.getD (v.length + 1) 0 = x i + c := by
      have := getD_last v₁ (v₁.getD i 0 + v₁.getD v.length 0)
      simp only [v₁, List.length_append, List.length_singleton] at this
      rw [this, getD_push _ _ (by omega), getD_last, hx i hi]
    have hacc : v₃.getD (v.length + 2) 0 = v.getD acc 0 * (x i + c) := by
      have := getD_last v₂ (v₂.getD acc 0 * v₂.getD (v.length + 1) 0)
      simp only [v₂, v₁, List.length_append, List.length_singleton] at this
      rw [show v.length + 2 = v.length + 1 + 1 by omega, this, ← h₂,
        getD_push _ _ (by simp; omega), getD_push _ _ ha]
    have hrun : run v (prodOps acc v.length (.plus i c :: ts)) =
        run v₃ (prodOps (v.length + 2) (v.length + 3) ts) := by
      simp [prodOps, run, Op.eval, v₃, v₂, v₁]
    refine ⟨⟨trivial, ⟨by omega, by simp⟩, ⟨by simp; omega, by simp⟩, ?_⟩, ?_, ?_⟩
    · simpa [hl₃, v₃, v₂, v₁, Nat.add_assoc] using ih.1
    · simpa [prodIdx, hrun] using ih.2.1
    · rw [show prodIdx acc v.length (.plus i c :: ts) = prodIdx (v.length + 2) (v.length + 3) ts
        from rfl, hrun, ih.2.2, hacc]
      simp [Term.value, mul_assoc]
  | .minus i c :: ts, v, acc, ha, hm, hx, hts => by
    have hi : i < m := hts _ (List.mem_cons_self ..)
    set v₁ := v ++ [(c : ℤ)]
    set v₂ := v₁ ++ [v₁.getD i 0 - v₁.getD v.length 0]
    set v₃ := v₂ ++ [v₂.getD acc 0 * v₂.getD (v.length + 1) 0]
    have hl₃ : v₃.length = v.length + 3 := by simp [v₃, v₂, v₁]
    have hx₃ : ∀ k < m, v₃.getD k 0 = x k := fun k hk => by
      rw [getD_push _ _ (by simp [v₂, v₁]; omega), getD_push _ _ (by simp [v₁]; omega),
        getD_push _ _ (by omega), hx k hk]
    have ih := prod_spec x m ts v₃ (v.length + 2) (by omega) (by omega) hx₃
      (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    rw [hl₃] at ih
    have h₂ : v₂.getD (v.length + 1) 0 = x i - c := by
      have := getD_last v₁ (v₁.getD i 0 - v₁.getD v.length 0)
      simp only [v₁, List.length_append, List.length_singleton] at this
      rw [this, getD_push _ _ (by omega), getD_last, hx i hi]
    have hacc : v₃.getD (v.length + 2) 0 = v.getD acc 0 * (x i - c) := by
      have := getD_last v₂ (v₂.getD acc 0 * v₂.getD (v.length + 1) 0)
      simp only [v₂, v₁, List.length_append, List.length_singleton] at this
      rw [show v.length + 2 = v.length + 1 + 1 by omega, this, ← h₂,
        getD_push _ _ (by simp; omega), getD_push _ _ ha]
    have hrun : run v (prodOps acc v.length (.minus i c :: ts)) =
        run v₃ (prodOps (v.length + 2) (v.length + 3) ts) := by
      simp [prodOps, run, Op.eval, v₃, v₂, v₁]
    refine ⟨⟨trivial, ⟨by omega, by simp⟩, ⟨by simp; omega, by simp⟩, ?_⟩, ?_, ?_⟩
    · simpa [hl₃, v₃, v₂, v₁, Nat.add_assoc] using ih.1
    · simpa [prodIdx, hrun] using ih.2.1
    · rw [show prodIdx acc v.length (.minus i c :: ts) = prodIdx (v.length + 2) (v.length + 3) ts
        from rfl, hrun, ih.2.2, hacc]
      simp [Term.value, mul_assoc]

end Prog


namespace Prog

/-- Factors of the numerator of one cell (input register `i`, step `d`). -/
def numTerms (w : ℚ) (i : ℕ) (d : ℤ) : List Term :=
  if 0 ≤ d then List.replicate d.toNat (.const (wNum w))
  else (List.range (-d).toNat).map (fun j => .minus i j) ++
    List.replicate (-d).toNat (.const w.den)

/-- Factors of the denominator of one cell. -/
def denTerms (w : ℚ) (i : ℕ) (d : ℤ) : List Term :=
  if 0 ≤ d then List.replicate d.toNat (.const w.den) ++
    (List.range d.toNat).map (fun j => .plus i (j + 1))
  else List.replicate (-d).toNat (.const (wNum w))

def allNum (w : RatWeights m) (g : Move m) : List Term :=
  (List.ofFn fun i : Fin m => numTerms (w.val i) i (g i)).flatten

def allDen (w : RatWeights m) (g : Move m) : List Term :=
  (List.ofFn fun i : Fin m => denTerms (w.val i) i (g i)).flatten

theorem prod_map_range (f : ℕ → ℤ) : ∀ k, ((List.range k).map f).prod = ∏ j ∈ Finset.range k, f j
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_map_range f k,
      Finset.prod_range_succ]
    simp

theorem index_num {w : ℚ} {i : ℕ} {d : ℤ} {t : Term} (ht : t ∈ numTerms w i d) :
    t.index ≤ i := by
  unfold numTerms at ht
  split_ifs at ht
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht; simp [Term.index]
  · rcases List.mem_append.mp ht with h | h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h; simp [Term.index]
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simp [Term.index]

theorem index_den {w : ℚ} {i : ℕ} {d : ℤ} {t : Term} (ht : t ∈ denTerms w i d) :
    t.index ≤ i := by
  unfold denTerms at ht
  split_ifs at ht
  · rcases List.mem_append.mp ht with h | h
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simp [Term.index]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h; simp [Term.index]
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht; simp [Term.index]

theorem index_allNum {w : RatWeights m} {g : Move m} {t : Term} (ht : t ∈ allNum w g) :
    t.index < m := by
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact (index_num ht).trans_lt i.isLt

theorem index_allDen {w : RatWeights m} {g : Move m} {t : Term} (ht : t ∈ allDen w g) :
    t.index < m := by
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact (index_den ht).trans_lt i.isLt

/-- Input values seen by the program: register `i` holds `x i`. -/
def inputs (x : Point m) : ℕ → ℤ := fun i => if h : i < m then (x ⟨i, h⟩ : ℤ) else 0

theorem num_value (w : ℚ) (x : ℕ) {i : ℕ} (y : ℕ → ℤ) (hy : y i = x) (d : ℤ)
    (hd : 0 ≤ (x : ℤ) + d) :
    ((numTerms w i d).map (Term.value y)).prod = (cellNum w x d : ℤ) := by
  unfold numTerms cellNum
  split_ifs with h
  · simp [Term.value]
  · rw [List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate,
      prod_map_range]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j < (-d).toNat := Finset.mem_range.mp hj
    simp only [Function.comp, Term.value, hy]
    rw [Nat.cast_sub (by omega)]

theorem den_value (w : ℚ) (x : ℕ) {i : ℕ} (y : ℕ → ℤ) (hy : y i = x) (d : ℤ) :
    ((denTerms w i d).map (Term.value y)).prod = (cellDen w x d : ℤ) := by
  unfold denTerms cellDen
  split_ifs with h
  · rw [List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate,
      prod_map_range]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp, Term.value, hy]
    push_cast; ring
  · simp [Term.value]

theorem allNum_value (w : RatWeights m) (x : Point m) (g : Move m)
    (hf : Graver.stepFeasible x g) :
    ((allNum w g).map (Term.value (inputs x))).prod = (clearedNum w x g : ℤ) := by
  rw [allNum, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
    clearedNum]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  exact num_value _ _ _ (by simp [inputs]) _ (hf i)

theorem allDen_value (w : RatWeights m) (x : Point m) (g : Move m) :
    ((allDen w g).map (Term.value (inputs x))).prod = (clearedDen w x g : ℤ) := by
  rw [allDen, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
    clearedDen]
  push_cast
  refine Finset.prod_congr rfl fun i _ => den_value _ _ _ (by simp [inputs]) _

end Prog


namespace Prog

theorem run_getD : ∀ (os : List Op) (v : List ℤ) {k : ℕ}, k < v.length →
    (run v os).getD k 0 = v.getD k 0
  | [], _, _, _ => rfl
  | o :: os, v, k, h => by
    rw [run, run_getD os _ (by simp; omega), getD_push _ _ h]

theorem run_two (v : List ℤ) (a b : Op) :
    run v [a, b] = v ++ [a.eval v] ++ [b.eval (v ++ [a.eval v])] := rfl

/-- `x_k + g_k` for the first `k` coordinates, written at `n + 2j + 1`. -/
def feasOps (n : ℕ) (g : ℕ → ℤ) : ℕ → List Op
  | 0 => []
  | k + 1 => feasOps n g k ++ [.lit (g k), .add k (n + 2 * k)]

theorem feasOps_length (n : ℕ) (g : ℕ → ℤ) : ∀ k, (feasOps n g k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [feasOps, feasOps_length n g k]; omega

theorem feas_spec (x g : ℕ → ℤ) {m n : ℕ} (hm : m ≤ n) : ∀ k ≤ m, ∀ v : List ℤ,
    v.length = n → (∀ i < m, v.getD i 0 = x i) →
    Valid n (feasOps n g k) ∧ (run v (feasOps n g k)).length = n + 2 * k ∧
    (∀ j < n, (run v (feasOps n g k)).getD j 0 = v.getD j 0) ∧
    ∀ j < k, (run v (feasOps n g k)).getD (n + 2 * j + 1) 0 = x j + g j
  | 0, _, v, hv, _ => ⟨trivial, by simp [feasOps, run, hv], fun _ _ => rfl, fun _ h => absurd h (by omega)⟩
  | k + 1, hk, v, hv, hx => by
    obtain ⟨h1, h2, h3, h4⟩ := feas_spec x g hm k (by omega) v hv hx
    have hl := feasOps_length n g k
    set u := run v (feasOps n g k)
    have hu : u.length = n + 2 * k := h2
    have hux : u.getD k 0 = x k := by rw [h3 k (by omega), hx k (by omega)]
    have hrun : run v (feasOps n g (k + 1)) =
        u ++ [g k] ++ [u.getD k 0 + g k] := by
      rw [feasOps, run_append, run_two]
      simp only [Op.eval]
      rw [getD_push _ _ (show k < u.length by omega), show n + 2 * k = u.length by omega,
        getD_last]
    refine ⟨valid_append _ _ _ h1 ⟨trivial, ⟨by rw [hl]; omega, by rw [hl]; omega⟩, trivial⟩,
      ?_, ?_, ?_⟩
    · rw [hrun]; simp [h2]; omega
    · intro j hj
      rw [hrun, getD_push _ _ (by simp; omega), getD_push _ _ (by omega), h3 j hj]
    · intro j hj
      rw [hrun]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [getD_push _ _ (by simp; omega), getD_push _ _ (by omega), h4 j hjk]
      · have : j = k := by omega
        subst this
        rw [show n + 2 * j + 1 = (u ++ [g j]).length by simp; omega, getD_last, hux]

end Prog


namespace Prog

/-- Move entries as a function on register indices. -/
def gAt (g : Move m) : ℕ → ℤ := fun i => if h : i < m then g ⟨i, h⟩ else 0

/-- Index of the numerator's leading one, and of the denominator's. -/
def numStart (n : ℕ) : ℕ := n + 2 * m

def denStart (w : RatWeights m) (g : Move m) (n : ℕ) : ℕ :=
  numStart (m := m) n + 1 + (prodOps (numStart (m := m) n) (numStart (m := m) n + 1) (allNum w g)).length

def numIdx (w : RatWeights m) (g : Move m) (n : ℕ) : ℕ :=
  prodIdx (numStart (m := m) n) (numStart (m := m) n + 1) (allNum w g)

def denIdx (w : RatWeights m) (g : Move m) (n : ℕ) : ℕ :=
  prodIdx (denStart w g n) (denStart w g n + 1) (allDen w g)

/-- One move: feasibility sums, numerator, denominator and their difference. -/
def stepOps (w : RatWeights m) (g : Move m) (n : ℕ) : List Op :=
  feasOps n (gAt g) m ++ [Op.lit 1] ++
    prodOps (numStart (m := m) n) (numStart (m := m) n + 1) (allNum w g) ++ [Op.lit 1] ++
    prodOps (denStart w g n) (denStart w g n + 1) (allDen w g) ++
    [.sub (denIdx w g n) (numIdx w g n)]

theorem step_spec (w : RatWeights m) (g : Move m) (x : ℕ → ℤ) {n : ℕ} (hm : m ≤ n)
    (v : List ℤ) (hv : v.length = n) (hx : ∀ i < m, v.getD i 0 = x i) :
    Valid n (stepOps w g n) ∧
    (∀ j < n, (run v (stepOps w g n)).getD j 0 = v.getD j 0) ∧
    (∀ i < m, (run v (stepOps w g n)).getD (n + 2 * i + 1) 0 = x i + gAt g i) ∧
    (run v (stepOps w g n)).length = n + (stepOps w g n).length ∧
    (run v (stepOps w g n)).getD (n + (stepOps w g n).length - 1) 0 =
      ((allDen w g).map (Term.value x)).prod - ((allNum w g).map (Term.value x)).prod := by
  obtain ⟨f1, f2, f3, f4⟩ := feas_spec x (gAt g) hm m le_rfl v hv hx
  set u₀ := run v (feasOps n (gAt g) m)
  set a := numStart (m := m) n
  have ha : a = n + 2 * m := rfl
  set u₁ := u₀ ++ [(1 : ℤ)]
  have hl₁ : u₁.length = a + 1 := by simp [u₁, f2, ha]
  have hx₁ : ∀ i < m, u₁.getD i 0 = x i := fun i hi => by
    rw [getD_push _ _ (by omega), f3 i (by omega), hx i hi]
  obtain ⟨p1, p2, p3⟩ := prod_spec x m (allNum w g) u₁ a (by omega) (by omega) hx₁
    (fun t ht => index_allNum ht)
  rw [hl₁] at p1 p2 p3
  set u₂ := run u₁ (prodOps a (a + 1) (allNum w g))
  have hl₂ : u₂.length = denStart w g n := by
    simp only [u₂, length_run, hl₁, denStart]; rfl
  have hx₂ : ∀ i < m, u₂.getD i 0 = x i := fun i hi => by
    rw [run_getD _ _ (by omega), hx₁ i hi]
  have hp2 : numIdx w g n < u₂.length := p2
  set b := denStart w g n
  have hab : a + 1 ≤ b := Nat.le_add_right _ _
  set u₃ := u₂ ++ [(1 : ℤ)]
  have hl₃ : u₃.length = b + 1 := by simp [u₃, hl₂]
  have hx₃ : ∀ i < m, u₃.getD i 0 = x i := fun i hi => by
    rw [getD_push _ _ (by omega), hx₂ i hi]
  obtain ⟨q1, q2, q3⟩ := prod_spec x m (allDen w g) u₃ b (by omega) (by omega) hx₃
    (fun t ht => index_allDen ht)
  rw [hl₃] at q1 q2 q3
  set u₄ := run u₃ (prodOps b (b + 1) (allDen w g))
  have hnum : u₄.getD (numIdx w g n) 0 = ((allNum w g).map (Term.value x)).prod := by
    rw [run_getD _ _ (by simp [u₃]; omega), getD_push _ _ (by omega)]
    change u₂.getD (prodIdx a (a + 1) (allNum w g)) 0 = _
    rw [p3, show u₁.getD a 0 = 1 by rw [show a = u₀.length by omega]; exact getD_last _ _]
    ring
  have hden : u₄.getD (denIdx w g n) 0 = ((allDen w g).map (Term.value x)).prod := by
    change u₄.getD (prodIdx b (b + 1) (allDen w g)) 0 = _
    rw [q3, show u₃.getD b 0 = 1 by rw [← hl₂]; exact getD_last _ _]
    ring
  have hrun : run v (stepOps w g n) = u₄ ++ [u₄.getD (denIdx w g n) 0 - u₄.getD (numIdx w g n) 0] := by
    simp only [stepOps, run_append]
    rfl
  have hlen4 : u₄.length = b + 1 + (prodOps b (b + 1) (allDen w g)).length := by
    simp [u₄, length_run, hl₃]
  have hlen : (stepOps w g n).length + n = u₄.length + 1 := by
    simp only [stepOps, List.length_append, List.length_singleton, feasOps_length, hlen4]
    simp only [b, denStart, numStart]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- validity
    have v1 : Valid n (feasOps n (gAt g) m ++ [Op.lit 1]) :=
      valid_append _ _ _ f1 ⟨trivial, trivial⟩
    have v2 : Valid n (feasOps n (gAt g) m ++ [Op.lit 1] ++
        prodOps a (a + 1) (allNum w g)) :=
      valid_append _ _ _ v1 (by simpa [feasOps_length, ha, Nat.add_assoc] using p1)
    have v3 : Valid n (feasOps n (gAt g) m ++ [Op.lit 1] ++ prodOps a (a + 1) (allNum w g) ++
        [Op.lit 1]) := valid_append _ _ _ v2 ⟨trivial, trivial⟩
    have v4 : Valid n (feasOps n (gAt g) m ++ [Op.lit 1] ++ prodOps a (a + 1) (allNum w g) ++
        [Op.lit 1] ++ prodOps b (b + 1) (allDen w g)) := by
      refine valid_append _ _ _ v3 ?_
      have : n + (feasOps n (gAt g) m ++ [Op.lit 1] ++ prodOps a (a + 1) (allNum w g) ++
          [Op.lit 1]).length = b + 1 := by
        simp only [List.length_append, List.length_singleton, feasOps_length, b, denStart, a,
          numStart]
        omega
      rw [this]; exact q1
    refine valid_append _ _ _ v4 ⟨⟨?_, ?_⟩, trivial⟩
    · have : n + (feasOps n (gAt g) m ++ [Op.lit 1] ++ prodOps a (a + 1) (allNum w g) ++
          [Op.lit 1] ++ prodOps b (b + 1) (allDen w g)).length = u₄.length := by
        simp only [List.length_append, List.length_singleton, feasOps_length, hlen4, b,
          denStart, a, numStart]
        omega
      rw [this]; exact q2
    · have : n + (feasOps n (gAt g) m ++ [Op.lit 1] ++ prodOps a (a + 1) (allNum w g) ++
          [Op.lit 1] ++ prodOps b (b + 1) (allDen w g)).length = u₄.length := by
        simp only [List.length_append, List.length_singleton, feasOps_length, hlen4, b,
          denStart, a, numStart]
        omega
      rw [this]
      have : numIdx w g n < u₂.length := p2
      simp [u₄, length_run, u₃] at this ⊢
      omega
  · intro j hj
    rw [hrun, getD_push _ _ (by omega), run_getD _ _ (by simp [u₃]; omega),
      getD_push _ _ (by omega), run_getD _ _ (by omega), getD_push _ _ (by omega), f3 j hj]
  · intro i hi
    rw [hrun, getD_push _ _ (by omega), run_getD _ _ (by simp [u₃]; omega),
      getD_push _ _ (by omega), run_getD _ _ (by omega), getD_push _ _ (by omega), f4 i hi]
  · rw [hrun]; simp; omega
  · rw [hrun, show n + (stepOps w g n).length - 1 = u₄.length by omega, getD_last, hnum, hden]

end Prog


namespace Prog

/-- Blocks for a list of moves, one after the other. -/
def allOps (w : RatWeights m) : ℕ → List (Move m) → List Op
  | _, [] => []
  | n, g :: gs => stepOps w g n ++ allOps w (n + (stepOps w g n).length) gs

/-- For each move: the feasibility registers and the register of `D - N`. -/
def readout (w : RatWeights m) : ℕ → List (Move m) → List (List ℕ × ℕ)
  | _, [] => []
  | n, g :: gs => ((List.range m).map (fun i => n + 2 * i + 1), n + (stepOps w g n).length - 1) ::
      readout w (n + (stepOps w g n).length) gs

/-- The test read from the registers. -/
def Passes (u : List ℤ) (l : List (List ℕ × ℕ)) : Prop :=
  ∀ p ∈ l, (∀ f ∈ p.1, 0 ≤ u.getD f 0) → 0 ≤ u.getD p.2 0

theorem stepOps_length_pos (w : RatWeights m) (g : Move m) (n : ℕ) :
    2 * m + 1 ≤ (stepOps w g n).length := by
  simp [stepOps, feasOps_length]

theorem all_spec (w : RatWeights m) (x : ℕ → ℤ) : ∀ (gs : List (Move m)) {n : ℕ}, m ≤ n →
    ∀ v : List ℤ, v.length = n → (∀ i < m, v.getD i 0 = x i) →
    Valid n (allOps w n gs) ∧
    (∀ j < n, (run v (allOps w n gs)).getD j 0 = v.getD j 0) ∧
    (run v (allOps w n gs)).length = n + (allOps w n gs).length ∧
    (∀ p ∈ readout w n gs, (∀ f ∈ p.1, f < (run v (allOps w n gs)).length) ∧
      p.2 < (run v (allOps w n gs)).length) ∧
    (Passes (run v (allOps w n gs)) (readout w n gs) ↔
      ∀ g ∈ gs, (∀ i < m, 0 ≤ x i + gAt g i) →
        ((allNum w g).map (Term.value x)).prod ≤ ((allDen w g).map (Term.value x)).prod)
  | [], n, _, v, hv, _ => ⟨trivial, fun _ _ => rfl, by simp [allOps, run, hv], by simp [readout],
      by simp [Passes, readout]⟩
  | g :: gs, n, hm, v, hv, hx => by
    obtain ⟨s1, s2, s3, s4, s5⟩ := step_spec w g x hm v hv hx
    set u := run v (stepOps w g n)
    set k := (stepOps w g n).length
    have hk := stepOps_length_pos w g n
    have hxu : ∀ i < m, u.getD i 0 = x i := fun i hi => by rw [s2 i (by omega), hx i hi]
    obtain ⟨r1, r2, r3, r4, r5⟩ := all_spec w x gs (n := n + k) (by omega) u s4 hxu
    have hrun : run v (allOps w n (g :: gs)) = run u (allOps w (n + k) gs) := by
      simp only [allOps, run_append]; rfl
    have hl : (allOps w n (g :: gs)).length = k + (allOps w (n + k) gs).length := by
      simp [allOps, k]
    rw [hrun]
    refine ⟨valid_append _ _ _ s1 r1, fun j hj => ?_, by rw [r3, hl]; omega, ?_, ?_⟩
    · rw [r2 j (by omega), s2 j hj]
    · intro p hp
      simp only [readout, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨fun f hf => ?_, by rw [r3]; omega⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have := List.mem_range.mp hi
        rw [r3]; omega
      · exact r4 p hp
    · have e1 : ∀ i < m, (run u (allOps w (n + k) gs)).getD (n + 2 * i + 1) 0 = x i + gAt g i :=
        fun i hi => by rw [r2 _ (by omega), s3 i hi]
      have e2 : (run u (allOps w (n + k) gs)).getD (n + (stepOps w g n).length - 1) 0 =
          ((allDen w g).map (Term.value x)).prod - ((allNum w g).map (Term.value x)).prod := by
        rw [r2 _ (by omega), s5]
      simp only [Passes, readout, List.mem_cons, forall_eq_or_imp] at r5 ⊢
      rw [← Passes] at r5 ⊢
      rw [r5]
      apply and_congr_left'
      simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rw [e2, sub_nonneg]
      constructor
      · intro h hf
        exact h fun i hi => by rw [e1 i hi]; exact hf i hi
      · intro h hf
        exact h fun i hi => by rw [← e1 i hi]; exact hf i hi

end Prog


namespace Prog

/-! ### Reading signs: `intBits z` starts with `decide (z < 0)` -/

/-- Run `k` if every listed register is nonnegative, otherwise `neg`. -/
def guard (regs : List ℕ) (k neg : Cmd) : Cmd :=
  regs.foldr (fun r c => Cmd.branch r neg c neg) k

theorem select_sign (z : ℤ) (e a b : Cmd) :
    Cmd.select (intBits z) e a b = if z < 0 then b else a := by
  by_cases h : z < 0 <;> simp [intBits, Cmd.select, h]

theorem guard_runs {σ : Cmd.Store} {u : List ℤ} (hS : Slots σ u) {k neg : Cmd}
    {Tk Tn : ℕ} {ρk ρn : Cmd.Store} (hk : Cmd.Runs k σ Tk ρk) (hn : Cmd.Runs neg σ Tn ρn) :
    ∀ regs : List ℕ, (∀ r ∈ regs, r < u.length) →
    Cmd.Runs (guard regs k neg) σ (regs.length + max Tk Tn)
      (if ∀ f ∈ regs, 0 ≤ u.getD f 0 then ρk else ρn)
  | [], _ => by simpa [guard] using hk.mono (le_max_left _ _)
  | r :: rs, hr => by
    have ih := guard_runs hS hk hn rs fun f hf => hr f (List.mem_cons_of_mem _ hf)
    have hσ : σ r = intBits (u.getD r 0) := hS.get (hr r (List.mem_cons_self ..))
    change Cmd.Runs (Cmd.branch r neg (guard rs k neg) neg) σ _ _
    by_cases h : u.getD r 0 < 0
    · have : ¬∀ f ∈ r :: rs, 0 ≤ u.getD f 0 := fun hall => by
        have := hall r (List.mem_cons_self ..); omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
      refine (Cmd.Runs.branch (by rw [hσ, select_sign, ite_eq_left_of_eq_true _ _ (eq_true h)]; exact hn)).mono ?_
      simp only [List.length_cons]; omega
    · have e : (∀ f ∈ r :: rs, 0 ≤ u.getD f 0) ↔ ∀ f ∈ rs, 0 ≤ u.getD f 0 := by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
      simp only [e]
      refine (Cmd.Runs.branch (by rw [hσ, select_sign, ite_eq_right_of_eq_false _ _ (eq_false h)]; exact ih)).mono ?_
      simp only [List.length_cons]; omega

instance (u : List ℤ) (l : List (List ℕ × ℕ)) : Decidable (Passes u l) := by
  unfold Passes; infer_instance

/-- Run `yes` exactly when the registers pass every test. -/
def decideAll : List (List ℕ × ℕ) → Cmd → Cmd → Cmd
  | [], yes, _ => yes
  | p :: ps, yes, no =>
    guard p.1 (Cmd.branch p.2 no (decideAll ps yes no) no) (decideAll ps yes no)

def decideCost (l : List (List ℕ × ℕ)) : ℕ := (l.map fun p => p.1.length + 1).sum

theorem decide_runs {σ : Cmd.Store} {u : List ℤ} (hS : Slots σ u) {yes no : Cmd}
    {T : ℕ} {ρy ρn : Cmd.Store} (hy : Cmd.Runs yes σ T ρy) (hn : Cmd.Runs no σ T ρn) :
    ∀ l : List (List ℕ × ℕ), (∀ p ∈ l, (∀ f ∈ p.1, f < u.length) ∧ p.2 < u.length) →
    ∃ T' ≤ decideCost l + T, Cmd.Runs (decideAll l yes no) σ T'
      (if Passes u l then ρy else ρn)
  | [], _ => ⟨T, by simp [decideCost], by simpa [decideAll, Passes] using hy⟩
  | p :: ps, hl => by
    obtain ⟨Tc, hTc, hc⟩ := decide_runs hS hy hn ps fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hf, hr⟩ := hl p (List.mem_cons_self ..)
    have hσ : σ p.2 = intBits (u.getD p.2 0) := hS.get hr
    set ρc := if Passes u ps then ρy else ρn
    have inner : Cmd.Runs (Cmd.branch p.2 no (decideAll ps yes no) no) σ (max T Tc + 1)
        (if 0 ≤ u.getD p.2 0 then ρc else ρn) := by
      by_cases h : u.getD p.2 0 < 0
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact (Cmd.Runs.branch (by rw [hσ, select_sign, ite_eq_left_of_eq_true _ _ (eq_true h)]; exact hn)).mono
          (by omega)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        exact (Cmd.Runs.branch (by rw [hσ, select_sign, ite_eq_right_of_eq_false _ _ (eq_false h)]; exact hc)).mono
          (by omega)
    have hg := guard_runs hS inner hc p.1 hf
    refine ⟨_, ?_, hg.congr ?_⟩
    · simp only [decideCost, List.map_cons, List.sum_cons] at hTc ⊢
      omega
    · have hP : Passes u (p :: ps) ↔ ((∀ f ∈ p.1, 0 ≤ u.getD f 0) → 0 ≤ u.getD p.2 0) ∧
          Passes u ps := by
        simp [Passes]
      by_cases h1 : ∀ f ∈ p.1, 0 ≤ u.getD f 0 <;> by_cases h2 : 0 ≤ u.getD p.2 0 <;>
        by_cases h3 : Passes u ps <;> simp_all [ρc]

end Prog


namespace Prog

theorem feasible_iff (x : Point m) (g : Move m) :
    (∀ i < m, 0 ≤ inputs x i + gAt g i) ↔ Graver.stepFeasible x g := by
  constructor
  · intro h i
    have := h i i.isLt
    simpa [inputs, gAt] using this
  · intro h i hi
    simpa [inputs, gAt, hi] using h ⟨i, hi⟩

/-- The registers computed by `allOps` pass the sign tests exactly when `x` is certified. -/
theorem passes_iff (w : RatWeights m) (gs : List (Move m)) (x : Point m) {n : ℕ} (hm : m ≤ n)
    (v : List ℤ) (hv : v.length = n) (hx : ∀ i < m, v.getD i 0 = inputs x i) :
    Passes (run v (allOps w n gs)) (readout w n gs) ↔ certified w gs.toFinset x := by
  rw [(all_spec w (inputs x) gs hm v hv hx).2.2.2.2, certified_iff_cleared]
  simp only [List.mem_toFinset]
  refine forall₂_congr fun g _ => ?_
  rw [feasible_iff]
  refine imp_congr_right fun hf => ?_
  rw [allNum_value w x g hf, allDen_value]
  exact_mod_cast Iff.rfl

end Prog


namespace Prog

/-- Machine command for the move list `gs`: compute every product, then push the bit
`certified w gs.toFinset x` onto `out`. -/
def certifyCmd (M : Division.FastMultiply) (w : RatWeights m) (gs : List (Move m)) (n out : ℕ) :
    Cmd :=
  compile M n (allOps w n gs) ;; decideAll (readout w n gs) (Cmd.push out true) (Cmd.push out false)

section
variable {M : Division.FastMultiply} {U : ℤ × ℤ → ℕ}
  (hU : ∀ (p : ℤ × ℤ) (σ : Cmd.Store) (i j d : ℕ), i < d → j < d → σ i = intBits p.1 →
      σ j = intBits p.2 → (∀ r, d ≤ r → σ r = []) →
      Cmd.Runs (M.call i j d) σ (U p) (Function.update σ d (intBits (p.1 * p.2))))
include hU

/-- The certificate command computes `decide (certified w G x)`: registers `0, …, m-1`
hold `x`, the registers below `n` are left unchanged, and the cost is the program's time
plus one branch per sign read and one push. -/
theorem certify_runs (w : RatWeights m) (gs : List (Move m)) (x : Point m)
    {σ : Cmd.Store} {v : List ℤ} (hS : Slots σ v) (hm : m ≤ v.length)
    (hx : ∀ i < m, v.getD i 0 = inputs x i) (out : ℕ) :
    ∃ τ, Slots τ (run v (allOps w v.length gs)) ∧
      Cmd.Runs (certifyCmd M w gs v.length out) σ
        (time U v (allOps w v.length gs) + (decideCost (readout w v.length gs) + 1))
        (Function.update τ out (decide (certified w gs.toFinset x) :: τ out)) := by
  obtain ⟨a1, -, -, a4, -⟩ := all_spec w (inputs x) gs hm v rfl hx
  obtain ⟨τ, hτ, hτS⟩ := compile_runs hU (allOps w v.length gs) hS a1
  obtain ⟨T, hT, hd⟩ := decide_runs hτS (Cmd.Runs.push (r := out) (a := true))
    (Cmd.Runs.push (r := out) (a := false)) _ a4
  refine ⟨τ, hτS, ((hτ.seq hd).mono (Nat.add_le_add_left hT _)).congr ?_⟩
  have hp := passes_iff w gs x hm v rfl hx
  split_ifs with h
  · simp [hp.mp h]
  · simp [mt hp.mpr h]

end

end Prog


/-! ### Sizes of every intermediate value -/

namespace Prog

/-- Every value in `v` has at most `ℓ` bits. -/
def Small (ℓ : ℕ) (v : List ℤ) : Prop := ∀ z ∈ v, z.natAbs.size ≤ ℓ

theorem Small.append {ℓ : ℕ} {v u : List ℤ} (hv : Small ℓ v) (hu : Small ℓ u) : Small ℓ (v ++ u) :=
  fun z hz => (List.mem_append.mp hz).elim (hv z) (hu z)

theorem Small.mono {ℓ ℓ' : ℕ} {v : List ℤ} (h : Small ℓ v) (hl : ℓ ≤ ℓ') : Small ℓ' v :=
  fun z hz => (h z hz).trans hl

theorem mul_size (a b : ℤ) : (a * b).natAbs.size ≤ a.natAbs.size + b.natAbs.size := by
  rw [Int.natAbs_mul, Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem sub_size {a b : ℤ} {k : ℕ} (ha : a.natAbs.size ≤ k) (hb : b.natAbs.size ≤ k) :
    (a - b).natAbs.size ≤ k + 1 := by
  rw [Nat.size_le] at ha hb ⊢
  have := Int.natAbs_sub_le a b
  rw [pow_succ]; omega

theorem size_le_of_natAbs_le {z : ℤ} {X : ℕ} (h : z.natAbs ≤ X) : z.natAbs.size ≤ X.size :=
  Nat.size_le_size h

/-- The literal a term pushes. -/
def Term.lit : Term → ℕ
  | .const c => c
  | .plus _ c => c
  | .minus _ c => c

/-- One factor: the values appended and the new accumulator. -/
theorem prod_cons (x : ℕ → ℤ) {m : ℕ} (t : Term) (ts : List Term) (v : List ℤ) (acc : ℕ)
    (ha : acc < v.length) (hm : m ≤ v.length) (hx : ∀ i < m, v.getD i 0 = x i)
    (ht : t.index < m) :
    ∃ u : List ℤ, 0 < u.length ∧
      run v (prodOps acc v.length (t :: ts)) =
        run (v ++ u) (prodOps (v.length + u.length - 1) (v.length + u.length) ts) ∧
      (∀ z ∈ u, z = t.lit ∨ z = t.value x ∨ z = v.getD acc 0 * t.value x) ∧
      (v ++ u).getD (v.length + u.length - 1) 0 = v.getD acc 0 * t.value x := by
  cases t with
  | const c =>
    refine ⟨[(c : ℤ), v.getD acc 0 * c], by simp, ?_, ?_, ?_⟩
    · simp only [prodOps, run, Op.eval, List.cons_append, List.nil_append]
      rw [getD_push _ _ ha, getD_last]
      simp
    · simp [Term.lit, Term.value]
    · rw [show v ++ [(c : ℤ), v.getD acc 0 * c] = v ++ [(c : ℤ)] ++ [v.getD acc 0 * c] by simp,
        show v.length + [(c : ℤ), v.getD acc 0 * c].length - 1 = (v ++ [(c : ℤ)]).length by simp,
        getD_last]
      rfl
  | plus i c =>
    have hi : i < m := ht
    have hxi : v.getD i 0 = x i := hx i hi
    refine ⟨[(c : ℤ), x i + c, v.getD acc 0 * (x i + c)], by simp, ?_, ?_, ?_⟩
    · simp only [prodOps, run, Op.eval, List.cons_append, List.nil_append]
      rw [getD_push _ _ (by omega), hxi, getD_last, getD_push _ _ (by simp; omega),
        getD_push _ _ ha, show v.length + 1 = (v ++ [(c : ℤ)]).length by simp, getD_last]
      simp
    · simp [Term.lit, Term.value]
    · rw [show v ++ [(c : ℤ), x i + c, v.getD acc 0 * (x i + c)] =
          v ++ [(c : ℤ), x i + c] ++ [v.getD acc 0 * (x i + c)] by simp,
        show v.length + [(c : ℤ), x i + c, v.getD acc 0 * (x i + c)].length - 1 =
          (v ++ [(c : ℤ), x i + c]).length by simp, getD_last]
      rfl
  | minus i c =>
    have hi : i < m := ht
    have hxi : v.getD i 0 = x i := hx i hi
    refine ⟨[(c : ℤ), x i - c, v.getD acc 0 * (x i - c)], by simp, ?_, ?_, ?_⟩
    · simp only [prodOps, run, Op.eval, List.cons_append, List.nil_append]
      rw [getD_push _ _ (by omega), hxi, getD_last, getD_push _ _ (by simp; omega),
        getD_push _ _ ha, show v.length + 1 = (v ++ [(c : ℤ)]).length by simp, getD_last]
      simp
    · simp [Term.lit, Term.value]
    · rw [show v ++ [(c : ℤ), x i - c, v.getD acc 0 * (x i - c)] =
          v ++ [(c : ℤ), x i - c] ++ [v.getD acc 0 * (x i - c)] by simp,
        show v.length + [(c : ℤ), x i - c, v.getD acc 0 * (x i - c)].length - 1 =
          (v ++ [(c : ℤ), x i - c]).length by simp, getD_last]
      rfl

/-- Partial products grow by at most `F` bits per factor. -/
theorem prod_small (x : ℕ → ℤ) {m ℓ F : ℕ} : ∀ (ts : List Term) (v : List ℤ) (acc A : ℕ),
    acc < v.length → m ≤ v.length → (∀ i < m, v.getD i 0 = x i) →
    (∀ t ∈ ts, t.index < m ∧ (t.lit : ℤ).natAbs.size ≤ F ∧ (t.value x).natAbs.size ≤ F) →
    Small ℓ v → (v.getD acc 0).natAbs.size ≤ A → F ≤ ℓ → A + ts.length * F ≤ ℓ →
    Small ℓ (run v (prodOps acc v.length ts))
  | [], v, _, _, _, _, _, _, hv, _, _, _ => by simpa [prodOps, run] using hv
  | t :: ts, v, acc, A, ha, hm, hx, hts, hv, hA, hF, hl => by
    obtain ⟨hti, hlit, hval⟩ := hts t (List.mem_cons_self ..)
    obtain ⟨u, hu0, hrun, hmem, hlast⟩ := prod_cons x t ts v acc ha hm hx hti
    have hprod : (v.getD acc 0 * t.value x).natAbs.size ≤ A + F :=
      (mul_size _ _).trans (by omega)
    have hlen : ts.length * F + F = (t :: ts).length * F := by simp [Nat.succ_mul]
    have hu : Small ℓ u := fun z hz => by
      rcases hmem z hz with rfl | rfl | rfl
      · exact hlit.trans hF
      · exact hval.trans hF
      · exact hprod.trans (by omega)
    rw [hrun]
    have := prod_small x ts (v ++ u) (v.length + u.length - 1) (A + F)
      (by simp; omega) (by simp; omega)
      (fun i hi => by rw [List.getD_append _ _ _ _ (by omega), hx i hi])
      (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) (hv.append hu)
      (by rw [hlast]; exact hprod) hF (by omega)
    simpa using this

end Prog


namespace Prog

theorem prod_size (f : Term → ℤ) {F : ℕ} : ∀ ts : List Term, (∀ t ∈ ts, (f t).natAbs.size ≤ F) →
    ((ts.map f).prod).natAbs.size ≤ 1 + ts.length * F
  | [], _ => by simp
  | t :: ts, h => by
    have := prod_size f ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have ht := h t (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (mul_size _ _).trans (by rw [Nat.succ_mul]; omega)

theorem feas_small (x g : ℕ → ℤ) {m n ℓ : ℕ} (hm : m ≤ n)
    (hg : ∀ i < m, (g i).natAbs.size ≤ ℓ ∧ (x i + g i).natAbs.size ≤ ℓ) :
    ∀ k ≤ m, ∀ v : List ℤ, v.length = n → (∀ i < m, v.getD i 0 = x i) → Small ℓ v →
    Small ℓ (run v (feasOps n g k))
  | 0, _, v, _, _, hv => by simpa [feasOps, run] using hv
  | k + 1, hk, v, hl, hx, hv => by
    have ih := feas_small x g hm hg k (by omega) v hl hx hv
    obtain ⟨-, h2, h3, -⟩ := feas_spec x g hm k (by omega) v hl hx
    set u := run v (feasOps n g k)
    have hux : u.getD k 0 = x k := by rw [h3 k (by omega), hx k (by omega)]
    rw [feasOps, run_append, run_two]
    simp only [Op.eval]
    rw [getD_push _ _ (show k < u.length by omega), hux,
      show n + 2 * k = u.length by omega, getD_last]
    obtain ⟨g1, g2⟩ := hg k (by omega)
    refine (ih.append ?_).append ?_ <;> intro z hz <;> simp at hz <;> subst hz
    · exact g1
    · exact g2

/-- Sizes in one block: with every factor, literal and feasibility value at most `F` bits,
and `1 + (#factors) F ≤ ℓ₀`, every value fits in `ℓ₀ + 1` bits. -/
theorem step_small (w : RatWeights m) (g : Move m) (x : ℕ → ℤ) {n F ℓ₀ : ℕ} (hm : m ≤ n)
    (v : List ℤ) (hv : v.length = n) (hx : ∀ i < m, v.getD i 0 = x i) (hs : Small (ℓ₀ + 1) v)
    (hF1 : 1 ≤ F) (hF : F ≤ ℓ₀)
    (hg : ∀ i < m, (gAt g i).natAbs.size ≤ F ∧ (x i + gAt g i).natAbs.size ≤ F)
    (hN : ∀ t ∈ allNum w g, (t.lit : ℤ).natAbs.size ≤ F ∧ (t.value x).natAbs.size ≤ F)
    (hD : ∀ t ∈ allDen w g, (t.lit : ℤ).natAbs.size ≤ F ∧ (t.value x).natAbs.size ≤ F)
    (hKN : 1 + (allNum w g).length * F ≤ ℓ₀) (hKD : 1 + (allDen w g).length * F ≤ ℓ₀) :
    Small (ℓ₀ + 1) (run v (stepOps w g n)) := by
  set ℓ := ℓ₀ + 1
  have one : ((1 : ℤ)).natAbs.size ≤ F := by simpa using hF1
  have s0 := feas_small x (gAt g) hm (fun i hi => ⟨(hg i hi).1.trans (by omega),
    (hg i hi).2.trans (by omega)⟩) m le_rfl v hv hx hs
  obtain ⟨f1, f2, f3, f4⟩ := feas_spec x (gAt g) hm m le_rfl v hv hx
  set u₀ := run v (feasOps n (gAt g) m)
  set a := numStart (m := m) n
  have ha : a = n + 2 * m := rfl
  set u₁ := u₀ ++ [(1 : ℤ)]
  have hl₁ : u₁.length = a + 1 := by simp [u₁, f2, ha]
  have hx₁ : ∀ i < m, u₁.getD i 0 = x i := fun i hi => by
    rw [getD_push _ _ (by omega), f3 i (by omega), hx i hi]
  have s1 : Small ℓ u₁ := s0.append fun z hz => by simp at hz; subst hz; simp; omega
  have hacc₁ : (u₁.getD a 0).natAbs.size ≤ 1 := by
    rw [show a = u₀.length by omega, getD_last]; simp
  have s2 := prod_small (ℓ := ℓ) (F := F) x (allNum w g) u₁ a 1 (by omega) (by omega) hx₁
    (fun t ht => ⟨index_allNum ht, (hN t ht).1, (hN t ht).2⟩) s1 hacc₁ (by omega) (by omega)
  rw [hl₁] at s2
  set u₂ := run u₁ (prodOps a (a + 1) (allNum w g))
  have hl₂ : u₂.length = denStart w g n := by
    simp only [u₂, length_run, hl₁, denStart]; rfl
  have hx₂ : ∀ i < m, u₂.getD i 0 = x i := fun i hi => by
    rw [run_getD _ _ (by omega), hx₁ i hi]
  set b := denStart w g n
  have hab : a + 1 ≤ b := Nat.le_add_right _ _
  set u₃ := u₂ ++ [(1 : ℤ)]
  have hl₃ : u₃.length = b + 1 := by simp [u₃, hl₂]
  have hx₃ : ∀ i < m, u₃.getD i 0 = x i := fun i hi => by
    rw [getD_push _ _ (by omega), hx₂ i hi]
  have s3 : Small ℓ u₃ := s2.append fun z hz => by simp at hz; subst hz; simp; omega
  have hacc₃ : (u₃.getD b 0).natAbs.size ≤ 1 := by
    rw [← hl₂, getD_last]; simp
  have s4 := prod_small (ℓ := ℓ) (F := F) x (allDen w g) u₃ b 1 (by omega) (by omega) hx₃
    (fun t ht => ⟨index_allDen ht, (hD t ht).1, (hD t ht).2⟩) s3 hacc₃ (by omega) (by omega)
  rw [hl₃] at s4
  set u₄ := run u₃ (prodOps b (b + 1) (allDen w g))
  set o : Op := .sub (denIdx w g n) (numIdx w g n)
  have hrun : run v (stepOps w g n) = u₄ ++ [o.eval u₄] := by
    simp only [stepOps, run_append]
    rfl
  obtain ⟨-, -, -, s4', s5⟩ := step_spec w g x hm v hv hx
  have hlen : u₄.length = n + (stepOps w g n).length - 1 := by
    have := congrArg List.length hrun
    rw [s4'] at this; simp at this; omega
  have hlast : o.eval u₄ = ((allDen w g).map (Term.value x)).prod -
      ((allNum w g).map (Term.value x)).prod := by
    rw [← s5, hrun, ← hlen, getD_last]
  rw [hrun]
  refine s4.append fun z hz => ?_
  simp only [List.mem_singleton] at hz
  rw [hz, hlast]
  exact sub_size ((prod_size _ _ fun t ht => (hD t ht).2).trans hKD)
    ((prod_size _ _ fun t ht => (hN t ht).2).trans hKN)

end Prog


namespace Prog

theorem all_small (w : RatWeights m) (x : ℕ → ℤ) {F ℓ₀ : ℕ} (hF1 : 1 ≤ F) (hF : F ≤ ℓ₀) :
    ∀ (gs : List (Move m)), (∀ g ∈ gs,
      (∀ i < m, (gAt g i).natAbs.size ≤ F ∧ (x i + gAt g i).natAbs.size ≤ F) ∧
      (∀ t ∈ allNum w g, (t.lit : ℤ).natAbs.size ≤ F ∧ (t.value x).natAbs.size ≤ F) ∧
      (∀ t ∈ allDen w g, (t.lit : ℤ).natAbs.size ≤ F ∧ (t.value x).natAbs.size ≤ F) ∧
      1 + (allNum w g).length * F ≤ ℓ₀ ∧ 1 + (allDen w g).length * F ≤ ℓ₀) →
    ∀ {n : ℕ}, m ≤ n → ∀ v : List ℤ, v.length = n → (∀ i < m, v.getD i 0 = x i) →
    Small (ℓ₀ + 1) v → Small (ℓ₀ + 1) (run v (allOps w n gs))
  | [], _, _, _, v, _, _, hs => by simpa [allOps, run] using hs
  | g :: gs, hgs, n, hm, v, hv, hx, hs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hgs g (List.mem_cons_self ..)
    have s := step_small w g x hm v hv hx hs hF1 hF h1 h2 h3 h4 h5
    obtain ⟨-, s2, -, s4, -⟩ := step_spec w g x hm v hv hx
    have hk := stepOps_length_pos w g n
    simp only [allOps, run_append]
    exact all_small w x hF1 hF gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (by omega) _ s4 (fun i hi => by rw [s2 i (by omega), hx i hi]) s

/-! ### Factor bounds from one number `X` -/

theorem numTerms_length (w : ℚ) (i : ℕ) (d : ℤ) : (numTerms w i d).length ≤ 2 * d.natAbs := by
  unfold numTerms
  split_ifs <;> simp only [List.length_append, List.length_replicate, List.length_map,
    List.length_range] <;> omega

theorem denTerms_length (w : ℚ) (i : ℕ) (d : ℤ) : (denTerms w i d).length ≤ 2 * d.natAbs := by
  unfold denTerms
  split_ifs <;> simp only [List.length_append, List.length_replicate, List.length_map,
    List.length_range] <;> omega

theorem allNum_length (w : RatWeights m) (g : Move m) :
    (allNum w g).length ≤ 2 * ∑ i, (g i).natAbs := by
  rw [allNum, List.length_flatten, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => numTerms_length _ _ _

theorem allDen_length (w : RatWeights m) (g : Move m) :
    (allDen w g).length ≤ 2 * ∑ i, (g i).natAbs := by
  rw [allDen, List.length_flatten, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => denTerms_length _ _ _

/-- `X` bounds the weight numerators and denominators, and `x i + |g i|`. -/
def Dominated (w : RatWeights m) (x : Point m) (g : Move m) (X : ℕ) : Prop :=
  ∀ i, wNum (w.val i) ≤ X ∧ (w.val i).den ≤ X ∧ x i + (g i).natAbs ≤ X

theorem num_terms_le {w : ℚ} {xi : ℕ} {i : ℕ} {d : ℤ} {X : ℕ} (y : ℕ → ℤ) (hy : y i = xi)
    (hw : wNum w ≤ X) (hd : w.den ≤ X) (hx : xi + d.natAbs ≤ X) :
    ∀ t ∈ numTerms w i d, (t.lit : ℤ).natAbs ≤ X ∧ (t.value y).natAbs ≤ X := by
  intro t ht
  unfold numTerms at ht
  split_ifs at ht with h0
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht; simpa [Term.lit, Term.value] using hw
  · rcases List.mem_append.mp ht with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hj
      simp only [Term.lit, Term.value, hy, Int.natAbs_natCast]
      omega
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simpa [Term.lit, Term.value] using hd

theorem den_terms_le {w : ℚ} {xi : ℕ} {i : ℕ} {d : ℤ} {X : ℕ} (y : ℕ → ℤ) (hy : y i = xi)
    (hw : wNum w ≤ X) (hd : w.den ≤ X) (hx : xi + d.natAbs ≤ X) :
    ∀ t ∈ denTerms w i d, (t.lit : ℤ).natAbs ≤ X ∧ (t.value y).natAbs ≤ X := by
  intro t ht
  unfold denTerms at ht
  split_ifs at ht with h0
  · rcases List.mem_append.mp ht with h | h
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp h; simpa [Term.lit, Term.value] using hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hj
      simp only [Term.lit, Term.value, hy]
      omega
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht; simpa [Term.lit, Term.value] using hw

theorem allNum_le {w : RatWeights m} {x : Point m} {g : Move m} {X : ℕ} (h : Dominated w x g X) :
    ∀ t ∈ allNum w g, (t.lit : ℤ).natAbs ≤ X ∧ (t.value (inputs x)).natAbs ≤ X := by
  intro t ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact num_terms_le _ (by simp [inputs]) (h i).1 (h i).2.1 (h i).2.2 t ht

theorem allDen_le {w : RatWeights m} {x : Point m} {g : Move m} {X : ℕ} (h : Dominated w x g X) :
    ∀ t ∈ allDen w g, (t.lit : ℤ).natAbs ≤ X ∧ (t.value (inputs x)).natAbs ≤ X := by
  intro t ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact den_terms_le _ (by simp [inputs]) (h i).1 (h i).2.1 (h i).2.2 t ht

theorem feas_le {w : RatWeights m} {x : Point m} {g : Move m} {X : ℕ} (h : Dominated w x g X) :
    ∀ i < m, (gAt g i).natAbs ≤ X ∧ (inputs x i + gAt g i).natAbs ≤ X := by
  intro i hi
  have := (h ⟨i, hi⟩).2.2
  simp only [gAt, inputs, hi, ↓reduceDIte]
  omega

/-- Every value of the certificate program fits in `ℓ + X.size (4K + 1) + 2` bits, where `ℓ`
bounds the input slots and `K` bounds `‖g‖₁` over the moves. -/
theorem cert_small (w : RatWeights m) (gs : List (Move m)) (x : Point m) {X K ℓ : ℕ}
    (hX : 1 ≤ X) (hD : ∀ g ∈ gs, Dominated w x g X) (hK : ∀ g ∈ gs, ∑ i, (g i).natAbs ≤ K)
    (v : List ℤ) (hm : m ≤ v.length) (hx : ∀ i < m, v.getD i 0 = inputs x i)
    (hv : Small ℓ v) :
    Small (ℓ + X.size * (4 * K + 1) + 2) (run v (allOps w v.length gs)) := by
  set F := X.size
  have hF1 : 1 ≤ F := by
    simp only [F]; rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; omega
  have key := all_small (F := F) (ℓ₀ := ℓ + F * (4 * K + 1) + 1) w (inputs x) hF1
    (by nlinarith) gs ?_ hm v rfl hx (hv.mono (by omega))
  · simpa using key
  intro g hg
  have hd := hD g hg
  have hk := hK g hg
  have sz : ∀ z : ℤ, z.natAbs ≤ X → z.natAbs.size ≤ F := fun z hz => size_le_of_natAbs_le hz
  have lenN := allNum_length w g
  have lenD := allDen_length w g
  have mono : ∀ k, k ≤ 2 * K → 1 + k * F ≤ ℓ + F * (4 * K + 1) + 1 := fun k hk' => by
    have : k * F ≤ F * (4 * K + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨fun i hi => ⟨sz _ (feas_le hd i hi).1, sz _ (feas_le hd i hi).2⟩,
    fun t ht => ⟨sz _ (allNum_le hd t ht).1, sz _ (allNum_le hd t ht).2⟩,
    fun t ht => ⟨sz _ (allDen_le hd t ht).1, sz _ (allDen_le hd t ht).2⟩,
    mono _ (by omega), mono _ (by omega)⟩

end Prog


namespace Prog

/-- Time of the certificate command, as a function of the bit bound
`ℓ' = ℓ + X.size (4K + 1) + 2` of `cert_small`. -/
theorem certify_cost {U : ℤ × ℤ → ℕ} {B : Budget}
    (hB : ∀ p, (U p : ℝ) ≤ B.soft (Division.argLength p))
    (w : RatWeights m) (gs : List (Move m)) (x : Point m) {X K ℓ : ℕ}
    (hX : 1 ≤ X) (hD : ∀ g ∈ gs, Dominated w x g X) (hK : ∀ g ∈ gs, ∑ i, (g i).natAbs ≤ K)
    (v : List ℤ) (hm : m ≤ v.length) (hx : ∀ i < m, v.getD i 0 = inputs x i)
    (hv : Small ℓ v) :
    ((time U v (allOps w v.length gs) + (decideCost (readout w v.length gs) + 1) : ℕ) : ℝ) ≤
      (allOps w v.length gs).length *
          (B.soft (2 * (ℓ + X.size * (4 * K + 1) + 2) + 4) +
            (471 * (ℓ + X.size * (4 * K + 1) + 2) + 1171)) +
        (decideCost (readout w v.length gs) + 1) := by
  have := time_le hB (allOps w v.length gs) v (cert_small w gs x hX hD hK v hm hx hv)
  push_cast at this ⊢
  linarith

end Prog


/-! ### Fiber membership: residuals `A x - b` and their signs -/

namespace Prog

/-- Add `c · x_i` to the accumulator for each pair `(i, c)`. -/
def linOps (acc n : ℕ) : List (ℕ × ℤ) → List Op
  | [] => []
  | (i, c) :: ts => [.lit c, .mul i n, .add acc (n + 1)] ++ linOps (n + 2) (n + 3) ts

def linIdx (acc n : ℕ) : List (ℕ × ℤ) → ℕ
  | [] => acc
  | _ :: ts => linIdx (n + 2) (n + 3) ts

theorem linOps_length (acc n : ℕ) : ∀ ts, (linOps acc n ts).length = 3 * ts.length
  | [] => rfl
  | (i, c) :: ts => by simp [linOps, linOps_length _ _ ts]; omega

theorem lin_spec (x : ℕ → ℤ) {m V : ℕ} : ∀ (ts : List (ℕ × ℤ)) (v : List ℤ) (acc A : ℕ),
    acc < v.length → m ≤ v.length → (∀ i < m, v.getD i 0 = x i) → (∀ p ∈ ts, p.1 < m) →
    (v.getD acc 0).natAbs ≤ A → (∀ p ∈ ts, p.2.natAbs ≤ V ∧ (x p.1 * p.2).natAbs ≤ V) →
    A + ts.length * V ≤ V' →  V ≤ V' →
    Valid v.length (linOps acc v.length ts) ∧
    linIdx acc v.length ts < (run v (linOps acc v.length ts)).length ∧
    (run v (linOps acc v.length ts)).getD (linIdx acc v.length ts) 0 =
      v.getD acc 0 + (ts.map fun p => x p.1 * p.2).sum ∧
    ∀ z ∈ run v (linOps acc v.length ts), z ∈ v ∨ z.natAbs ≤ V'
  | [], v, acc, _, ha, _, _, _, _, _, _, _ => ⟨trivial, by simpa [linIdx, linOps, run] using ha,
      by simp [linIdx, linOps, run], fun z hz => Or.inl (by simpa [linOps, run] using hz)⟩
  | (i, c) :: ts, v, acc, A, ha, hm, hx, hts, hA, hV, hl, hVV => by
    have hi : i < m := hts _ (List.mem_cons_self ..)
    obtain ⟨hc, hxc⟩ := hV _ (List.mem_cons_self ..)
    have hc : c.natAbs ≤ V := hc
    have hxc : (x i * c).natAbs ≤ V := hxc
    have hl' : A + ts.length * V + V ≤ V' := by
      rw [List.length_cons, Nat.succ_mul] at hl; omega
    set u := v ++ [c, x i * c, v.getD acc 0 + x i * c]
    have hu : u.length = v.length + 3 := by simp [u]
    have hrun : run v (linOps acc v.length ((i, c) :: ts)) =
        run u (linOps (v.length + 2) (v.length + 3) ts) := by
      simp only [linOps, run, Op.eval, List.cons_append, List.nil_append]
      rw [getD_push _ _ (by omega), hx i hi, getD_last, getD_push _ _ (by simp; omega),
        getD_push _ _ ha, show v.length + 1 = (v ++ [c]).length by simp, getD_last]
      simp [u]
    have hxu : ∀ k < m, u.getD k 0 = x k := fun k hk => by
      rw [List.getD_append _ _ _ _ (by omega), hx k hk]
    have hacc : u.getD (v.length + 2) 0 = v.getD acc 0 + x i * c := by
      rw [show u = v ++ [c, x i * c] ++ [v.getD acc 0 + x i * c] by simp [u],
        show v.length + 2 = (v ++ [c, x i * c]).length by simp, getD_last]
    have ih := lin_spec x ts u (v.length + 2) (A + V) (by omega) (by omega) hxu
      (fun p hp => hts p (List.mem_cons_of_mem _ hp))
      (by rw [hacc]; exact (Int.natAbs_add_le _ _).trans (by omega))
      (fun p hp => hV p (List.mem_cons_of_mem _ hp))
      (by rw [Nat.add_right_comm]; exact hl') hVV
    rw [hu] at ih
    rw [hrun]
    refine ⟨⟨trivial, ⟨by omega, by simp⟩, ⟨by simp; omega, by simp⟩, ?_⟩, ih.2.1, ?_, ?_⟩
    · simpa [u, Nat.add_assoc] using ih.1
    · rw [show linIdx acc v.length ((i, c) :: ts) = linIdx (v.length + 2) (v.length + 3) ts
        from rfl, ih.2.2.1, hacc]
      simp [add_assoc]
    · intro z hz
      rcases ih.2.2.2 z hz with h | h
      · simp only [u, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl | rfl
        · exact Or.inl h
        · exact Or.inr (hc.trans hVV)
        · exact Or.inr (hxc.trans hVV)
        · right
          refine (Int.natAbs_add_le _ _).trans ?_
          have := Nat.zero_le (ts.length * V)
          omega
      · exact Or.inr h

end Prog


namespace Prog

def coefs (a : ℕ → ℤ) (m : ℕ) : List (ℕ × ℤ) := (List.range m).map fun i => (i, a i)

/-- One residual: `r = Σ_{i<m} x_i a_i - b`, then `-r`. -/
def rowOps (a : ℕ → ℤ) (m bReg n : ℕ) : List Op :=
  [.lit 0] ++ linOps n (n + 1) (coefs a m) ++
    [.sub (linIdx n (n + 1) (coefs a m)) bReg, .lit 0, .sub (n + 3 * m + 2) (n + 3 * m + 1)]

theorem rowOps_length (a : ℕ → ℤ) (m bReg n : ℕ) : (rowOps a m bReg n).length = 3 * m + 4 := by
  simp [rowOps, linOps_length, coefs]

theorem sum_map_range (f : ℕ → ℤ) : ∀ k, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f k,
      Finset.sum_range_succ]
    simp

theorem row_spec (a x : ℕ → ℤ) {m n bReg V Bb W : ℕ} (hm : m ≤ n) (hb : bReg < n)
    (v : List ℤ) (hv : v.length = n) (hx : ∀ i < m, v.getD i 0 = x i)
    (ha : ∀ i < m, (a i).natAbs ≤ V ∧ (x i * a i).natAbs ≤ V) (hB : (v.getD bReg 0).natAbs ≤ Bb)
    (hW : m * V + V + Bb ≤ W) :
    Valid n (rowOps a m bReg n) ∧
    (run v (rowOps a m bReg n)).length = n + (3 * m + 4) ∧
    (∀ j < n, (run v (rowOps a m bReg n)).getD j 0 = v.getD j 0) ∧
    (run v (rowOps a m bReg n)).getD (n + 3 * m + 1) 0 =
      (∑ i ∈ Finset.range m, x i * a i) - v.getD bReg 0 ∧
    (run v (rowOps a m bReg n)).getD (n + 3 * m + 3) 0 =
      -((∑ i ∈ Finset.range m, x i * a i) - v.getD bReg 0) ∧
    ∀ z ∈ run v (rowOps a m bReg n), z ∈ v ∨ z.natAbs ≤ W := by
  set u₁ := v ++ [(0 : ℤ)]
  have hl₁ : u₁.length = n + 1 := by simp [u₁, hv]
  have hx₁ : ∀ i < m, u₁.getD i 0 = x i := fun i hi => by
    rw [getD_push _ _ (by omega), hx i hi]
  have hts : ∀ p ∈ coefs a m, p.1 < m := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; exact List.mem_range.mp hi
  have hV : ∀ p ∈ coefs a m, p.2.natAbs ≤ V ∧ (x p.1 * p.2).natAbs ≤ V := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; exact ha i (List.mem_range.mp hi)
  have h0 : (u₁.getD n 0).natAbs ≤ 0 := by rw [← hv, getD_last]; simp
  have hlen : (coefs a m).length = m := by simp [coefs]
  obtain ⟨l1, l2, l3, l4⟩ := lin_spec (V' := m * V + V) x (coefs a m) u₁ n 0 (by omega)
    (by omega) hx₁ hts h0 hV (by rw [hlen]; omega) (by omega)
  rw [hl₁] at l1 l2 l3 l4
  set u₂ := run u₁ (linOps n (n + 1) (coefs a m))
  have hl₂ : u₂.length = n + 1 + 3 * m := by
    simp only [u₂, length_run, hl₁, linOps_length, hlen]
  have hsum : u₂.getD (linIdx n (n + 1) (coefs a m)) 0 = ∑ i ∈ Finset.range m, x i * a i := by
    rw [l3, show u₁.getD n 0 = 0 by rw [← hv]; exact getD_last _ _, zero_add, coefs,
      List.map_map, ← sum_map_range]
    rfl
  have hbv : u₂.getD bReg 0 = v.getD bReg 0 := by
    rw [run_getD _ _ (by omega), getD_push _ _ (by omega)]
  set r := (∑ i ∈ Finset.range m, x i * a i) - v.getD bReg 0
  have hrun : run v (rowOps a m bReg n) = u₂ ++ [r] ++ [0] ++ [-r] := by
    have e : run v (rowOps a m bReg n) = run u₂ [.sub (linIdx n (n + 1) (coefs a m)) bReg,
        .lit 0, .sub (n + 3 * m + 2) (n + 3 * m + 1)] := by
      simp only [rowOps, run_append]; rfl
    rw [e]
    simp only [run, Op.eval, hsum, hbv]
    rw [show n + 3 * m + 2 = (u₂ ++ [r]).length by simp; omega, getD_last,
      getD_push _ _ (by simp; omega), show n + 3 * m + 1 = u₂.length by omega, getD_last]
    simp [r]
  have hr : r.natAbs ≤ m * V + V + Bb := by
    have hs : (∑ i ∈ Finset.range m, x i * a i).natAbs ≤ m * V := by
      have h1 := Finset.abs_sum_le_sum_abs (fun i => x i * a i) (Finset.range m)
      have h2 : ∑ i ∈ Finset.range m, |x i * a i| ≤ ∑ _i ∈ Finset.range m, (V : ℤ) :=
        Finset.sum_le_sum fun i hi => by
          have := (ha i (Finset.mem_range.mp hi)).2
          rw [Int.abs_eq_natAbs]; exact_mod_cast this
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      have : (((∑ i ∈ Finset.range m, x i * a i).natAbs : ℕ) : ℤ) ≤ (m * V : ℕ) := by
        rw [Int.natCast_natAbs]; push_cast; linarith
      exact_mod_cast this
    exact (Int.natAbs_sub_le _ _).trans (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : rowOps a m bReg n = ([.lit 0] ++ linOps n (n + 1) (coefs a m)) ++
        [.sub (linIdx n (n + 1) (coefs a m)) bReg, .lit 0, .sub (n + 3 * m + 2) (n + 3 * m + 1)] :=
      rfl
    rw [e]
    refine valid_append _ _ _ ⟨trivial, l1⟩ ?_
    simp only [List.length_append, List.length_singleton, linOps_length, hlen]
    exact ⟨⟨by omega, by omega⟩, trivial, ⟨by omega, by omega⟩, trivial⟩
  · rw [hrun]; simp [hl₂]; omega
  · intro j hj
    rw [hrun, getD_push _ _ (by simp; omega), getD_push _ _ (by simp; omega),
      getD_push _ _ (by omega), run_getD _ _ (by omega), getD_push _ _ (by omega)]
  · rw [hrun, getD_push _ _ (by simp; omega), getD_push _ _ (by simp; omega),
      show n + 3 * m + 1 = u₂.length by omega, getD_last]
  · rw [hrun, show n + 3 * m + 3 = (u₂ ++ [r] ++ [0]).length by simp; omega, getD_last]
  · intro z hz
    rw [hrun] at hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with ((hz | rfl) | rfl) | rfl
    · rcases l4 z hz with h | h
      · simp only [u₁, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inl h
        · exact Or.inr (by simp)
      · exact Or.inr (by omega)
    · exact Or.inr hr |>.imp_right (le_trans · (by omega))
    · exact Or.inr (by simp)
    · exact Or.inr (by rw [Int.natAbs_neg]; omega)

end Prog


namespace Prog

/-- Rows `0, …, k-1` of `A`; the right-hand side `b_j` sits in slot `bBase + j`. -/
def rowsOps (A : ℕ → ℕ → ℤ) (m bBase n : ℕ) : ℕ → List Op
  | 0 => []
  | k + 1 => rowsOps A m bBase n k ++ rowOps (A k) m (bBase + k) (n + k * (3 * m + 4))

/-- Slots of `r_j` and `-r_j` for `j < k`. -/
def zeroRegs (m n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => zeroRegs m n k ++ [n + k * (3 * m + 4) + 3 * m + 1, n + k * (3 * m + 4) + 3 * m + 3]

theorem rowsOps_length (A : ℕ → ℕ → ℤ) (m bBase n : ℕ) :
    ∀ k, (rowsOps A m bBase n k).length = k * (3 * m + 4)
  | 0 => by simp [rowsOps]
  | k + 1 => by
    rw [rowsOps, List.length_append, rowsOps_length A m bBase n k, rowOps_length]; ring

theorem rows_spec (A : ℕ → ℕ → ℤ) (x : ℕ → ℤ) {m n bBase s V Bb W : ℕ} (hm : m ≤ n)
    (hb : bBase + s ≤ n) (v : List ℤ) (hv : v.length = n) (hx : ∀ i < m, v.getD i 0 = x i)
    (ha : ∀ k < s, ∀ i < m, (A k i).natAbs ≤ V ∧ (x i * A k i).natAbs ≤ V)
    (hB : ∀ k < s, (v.getD (bBase + k) 0).natAbs ≤ Bb) (hW : m * V + V + Bb ≤ W) :
    ∀ k ≤ s,
    Valid n (rowsOps A m bBase n k) ∧
    (run v (rowsOps A m bBase n k)).length = n + k * (3 * m + 4) ∧
    (∀ j < n, (run v (rowsOps A m bBase n k)).getD j 0 = v.getD j 0) ∧
    (∀ r ∈ zeroRegs m n k, r < n + k * (3 * m + 4)) ∧
    ((∀ r ∈ zeroRegs m n k, 0 ≤ (run v (rowsOps A m bBase n k)).getD r 0) ↔
      ∀ j < k, ∑ i ∈ Finset.range m, x i * A j i = v.getD (bBase + j) 0) ∧
    ∀ z ∈ run v (rowsOps A m bBase n k), z ∈ v ∨ z.natAbs ≤ W
  | 0, _ => ⟨trivial, by simp [rowsOps, run, hv], fun _ _ => rfl, by simp [zeroRegs],
      by simp [zeroRegs], fun z hz => Or.inl (by simpa [rowsOps, run] using hz)⟩
  | k + 1, hk => by
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := rows_spec A x hm hb v hv hx ha hB hW k (by omega)
    set u := run v (rowsOps A m bBase n k)
    have hxu : ∀ i < m, u.getD i 0 = x i := fun i hi => by rw [i3 i (by omega), hx i hi]
    have hbu : u.getD (bBase + k) 0 = v.getD (bBase + k) 0 := i3 _ (by omega)
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := row_spec (A k) x (n := n + k * (3 * m + 4))
      (bReg := bBase + k) (W := W) (by nlinarith) (by nlinarith) u i2 hxu (ha k (by omega))
      (by rw [hbu]; exact hB k (by omega)) hW
    have hrun : run v (rowsOps A m bBase n (k + 1)) =
        run u (rowOps (A k) m (bBase + k) (n + k * (3 * m + 4))) := by
      rw [rowsOps, run_append]
    have hlen : n + k * (3 * m + 4) + (3 * m + 4) = n + (k + 1) * (3 * m + 4) := by ring
    rw [hrun]
    refine ⟨?_, by rw [r2, hlen], fun j hj => by rw [r3 j (by nlinarith), i3 j hj], ?_, ?_, ?_⟩
    · rw [rowsOps]
      refine valid_append _ _ _ i1 ?_
      rw [rowsOps_length]; exact r1
    · intro r hr
      simp only [zeroRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | rfl | rfl
      · have := i4 r hr; nlinarith
      · nlinarith
      · nlinarith
    · have old : ∀ r ∈ zeroRegs m n k,
          (run u (rowOps (A k) m (bBase + k) (n + k * (3 * m + 4)))).getD r 0 = u.getD r 0 :=
        fun r hr => r3 r (i4 r hr)
      simp only [zeroRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [show (∀ r, (r ∈ zeroRegs m n k ∨ r = n + k * (3 * m + 4) + 3 * m + 1 ∨
          r = n + k * (3 * m + 4) + 3 * m + 3) →
          0 ≤ (run u (rowOps (A k) m (bBase + k) (n + k * (3 * m + 4)))).getD r 0) ↔
          (∀ r ∈ zeroRegs m n k, 0 ≤ u.getD r 0) ∧
          0 ≤ (∑ i ∈ Finset.range m, x i * A k i) - v.getD (bBase + k) 0 ∧
          0 ≤ -((∑ i ∈ Finset.range m, x i * A k i) - v.getD (bBase + k) 0) from by
        constructor
        · intro h
          refine ⟨fun r hr => by rw [← old r hr]; exact h r (Or.inl hr), ?_, ?_⟩
          · have := h _ (Or.inr (Or.inl rfl)); rwa [r4, hbu] at this
          · have := h _ (Or.inr (Or.inr rfl)); rwa [r5, hbu] at this
        · rintro ⟨h1, h2, h3⟩ r (hr | rfl | rfl)
          · rw [old r hr]; exact h1 r hr
          · rw [r4, hbu]; exact h2
          · rw [r5, hbu]; exact h3]
      rw [i5]
      constructor
      · rintro ⟨h1, h2, h3⟩ j hj
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact h1 j hjk
        · have : j = k := by omega
          subst this; linarith
      · intro h
        refine ⟨fun j hj => h j (by omega), ?_, ?_⟩ <;> rw [h k (by omega)] <;> simp
    · intro z hz
      rcases r6 z hz with h | h
      · exact i6 z h
      · exact Or.inr h

end Prog


/-! ### The candidate test: nonnegativity, `A y = b`, and the certificate -/

namespace Prog

/-- Entries of `A` on register indices. -/
def aAt (M : Model s m) (k i : ℕ) : ℤ := if h : k < s ∧ i < m then M.A ⟨k, h.1⟩ ⟨i, h.2⟩ else 0

/-- The point read from the first `m` slots. -/
def readPoint (v : List ℤ) : Point m := fun i => (v.getD i 0).toNat

theorem feasible_iff_rows (M : Model s m) (b : RHS s) (v : List ℤ)
    (hy : ∀ i < m, 0 ≤ v.getD i 0) (hb : ∀ k : Fin s, v.getD (m + k) 0 = b k) :
    M.feasible b (readPoint v) ↔
      ∀ j < s, ∑ i ∈ Finset.range m, v.getD i 0 * aAt M j i = v.getD (m + j) 0 := by
  have row : ∀ k : Fin s, (M.A.mulVec fun i => ((readPoint v i : ℕ) : ℤ)) k =
      ∑ i ∈ Finset.range m, v.getD i 0 * aAt M k i := by
    intro k
    rw [Matrix.mulVec, dotProduct,
      ← Fin.sum_univ_eq_sum_range (fun i => v.getD i 0 * aAt M k i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [readPoint, aAt, k.isLt, i.isLt, and_self, ↓reduceDIte, Int.toNat_of_nonneg (hy i i.isLt)]
    ring
  constructor
  · intro h j hj
    have := congrFun h ⟨j, hj⟩
    rw [row] at this
    rw [this, hb ⟨j, hj⟩]
  · intro h
    funext k
    rw [row, h k k.isLt, hb k]

/-- Full program text: residual rows, then the certificate blocks. -/
def candOps (M : Model s m) (w : RatWeights m) (gs : List (Move m)) (n : ℕ) : List Op :=
  rowsOps (aAt M) m m n s ++ allOps w (n + s * (3 * m + 4)) gs

/-- Registers whose signs decide nonnegativity and `A y = b`. -/
def signRegs (m s n : ℕ) : List ℕ := List.range m ++ zeroRegs m n s

/-- The candidate test: push onto `out` whether the first `m` slots form a point of the
fiber (right-hand side in slots `m, …, m+s-1`) that passes the certificate for `gs`. -/
def candCmd (Mul : Division.FastMultiply) (M : Model s m) (w : RatWeights m) (gs : List (Move m))
    (n out : ℕ) : Cmd :=
  compile Mul n (candOps M w gs n) ;;
    guard (signRegs m s n)
      (decideAll (readout w (n + s * (3 * m + 4)) gs) (Cmd.push out true) (Cmd.push out false))
      (Cmd.push out false)

/-- What `candCmd` decides. -/
def CandOK (M : Model s m) (w : RatWeights m) (gs : List (Move m)) (b : RHS s) (v : List ℤ) :
    Prop :=
  (∀ i < m, 0 ≤ v.getD i 0) ∧ M.feasible b (readPoint v) ∧ certified w gs.toFinset (readPoint v)

instance (M : Model s m) (w : RatWeights m) (gs : List (Move m)) (b : RHS s) (v : List ℤ) :
    Decidable (CandOK M w gs b v) := by
  unfold CandOK Model.feasible; infer_instance

section
variable {Mul : Division.FastMultiply} {U : ℤ × ℤ → ℕ}
  (hU : ∀ (p : ℤ × ℤ) (σ : Cmd.Store) (i j d : ℕ), i < d → j < d → σ i = intBits p.1 →
      σ j = intBits p.2 → (∀ r, d ≤ r → σ r = []) →
      Cmd.Runs (Mul.call i j d) σ (U p) (Function.update σ d (intBits (p.1 * p.2))))
include hU

theorem cand_runs (M : Model s m) (w : RatWeights m) (gs : List (Move m)) (b : RHS s)
    {σ : Cmd.Store} {v : List ℤ} (hS : Slots σ v) (hn : m + s ≤ v.length)
    (hb : ∀ k : Fin s, v.getD (m + k) 0 = b k) (out : ℕ) :
    ∃ τ T, Slots τ (run v (candOps M w gs v.length)) ∧
      T ≤ time U v (candOps M w gs v.length) + (signRegs m s v.length).length +
        (decideCost (readout w (v.length + s * (3 * m + 4)) gs) + 1) ∧
      Cmd.Runs (candCmd Mul M w gs v.length out) σ T
        (Function.update τ out (decide (CandOK M w gs b v) :: τ out)) := by
  set n := v.length
  set n' := n + s * (3 * m + 4)
  set x : ℕ → ℤ := fun i => v.getD i 0
  -- crude bounds, only to instantiate `rows_spec`
  set V : ℕ := ∑ k ∈ Finset.range s, ∑ i ∈ Finset.range m,
    ((aAt M k i).natAbs + (x i * aAt M k i).natAbs)
  set Bb : ℕ := ∑ k ∈ Finset.range s, (v.getD (m + k) 0).natAbs
  have hV : ∀ k < s, ∀ i < m, (aAt M k i).natAbs ≤ V ∧ (x i * aAt M k i).natAbs ≤ V := by
    intro k hk i hi
    have h1 : (aAt M k i).natAbs + (x i * aAt M k i).natAbs ≤
        ∑ i ∈ Finset.range m, ((aAt M k i).natAbs + (x i * aAt M k i).natAbs) :=
      Finset.single_le_sum (f := fun i => (aAt M k i).natAbs + (x i * aAt M k i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    have h2 := Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range m,
        ((aAt M k i).natAbs + (x i * aAt M k i).natAbs)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    constructor <;> omega
  have hBb : ∀ k < s, (v.getD (m + k) 0).natAbs ≤ Bb := fun k hk =>
    Finset.single_le_sum (f := fun k => (v.getD (m + k) 0).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := rows_spec (aAt M) x (V := V) (Bb := Bb)
    (W := m * V + V + Bb) (s := s) (bBase := m) (by omega) (by omega) v rfl (fun _ _ => rfl)
    hV hBb le_rfl s le_rfl
  set u := run v (rowsOps (aAt M) m m n s)
  have hmn' : m ≤ n' := by have := Nat.zero_le (s * (3 * m + 4)); omega
  obtain ⟨a1, a2, -, a4, -⟩ := all_spec w (fun i => u.getD i 0) gs (n := n') hmn' u q2
    (fun _ _ => rfl)
  have hrun : run v (candOps M w gs n) = run u (allOps w n' gs) := by
    rw [candOps, run_append]
  have hvalid : Valid n (candOps M w gs n) := by
    rw [candOps]; refine valid_append _ _ _ q1 ?_
    rw [rowsOps_length]; exact a1
  obtain ⟨τ, hτ, hτS⟩ := compile_runs hU (candOps M w gs n) hS hvalid
  rw [hrun] at hτS
  set W := run u (allOps w n' gs)
  have hWlen : n' ≤ W.length := by simp only [W, length_run, q2, n']; omega
  obtain ⟨T₁, hT₁, hd⟩ := decide_runs hτS (Cmd.Runs.push (r := out) (a := true))
    (Cmd.Runs.push (r := out) (a := false)) _ a4
  have hregs : ∀ r ∈ signRegs m s n, r < W.length := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · have := List.mem_range.mp h; omega
    · have := q4 r h; omega
  have hg := guard_runs hτS hd (Cmd.Runs.push (r := out) (a := false)) _ hregs
  refine ⟨τ, _, by rw [hrun]; exact hτS, ?_, hτ.seq hg |>.congr ?_⟩
  · have : max T₁ 1 ≤ decideCost (readout w n' gs) + 1 := max_le hT₁ (by omega)
    omega
  -- the decided proposition
  have hWu : ∀ r < n', W.getD r 0 = u.getD r 0 := a2
  have hux : ∀ i < m, u.getD i 0 = v.getD i 0 := fun i hi => q3 i (by omega)
  have hsign : (∀ f ∈ signRegs m s n, 0 ≤ W.getD f 0) ↔
      (∀ i < m, 0 ≤ v.getD i 0) ∧
        ∀ j < s, ∑ i ∈ Finset.range m, x i * aAt M j i = v.getD (m + j) 0 := by
    rw [← q5]
    simp only [signRegs, List.mem_append, List.mem_range]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun r hr => ?_⟩
      · have := h i (Or.inl hi); rwa [hWu i (by omega), hux i hi] at this
      · have := h r (Or.inr hr); rwa [hWu r (q4 r hr)] at this
    · rintro ⟨h1, h2⟩ f (hf | hf)
      · rw [hWu f (by omega), hux f hf]; exact h1 f hf
      · rw [hWu f (q4 f hf)]; exact h2 f hf
  by_cases hpos : ∀ i < m, 0 ≤ v.getD i 0
  · have hfeas := feasible_iff_rows M b v hpos hb
    have hcert := passes_iff w gs (readPoint v) (n := n') hmn' u q2 (fun i hi => by
      rw [hux i hi]
      simp only [inputs, readPoint, hi, ↓reduceDIte, Int.toNat_of_nonneg (hpos i hi)])
    by_cases hA : M.feasible b (readPoint v)
    · have hs : ∀ f ∈ signRegs m s n, 0 ≤ W.getD f 0 := hsign.mpr ⟨hpos, hfeas.mp hA⟩
      by_cases hc : certified w gs.toFinset (readPoint v)
      · have hP : Passes W (readout w n' gs) := hcert.mpr hc
        have : CandOK M w gs b v := ⟨hpos, hA, hc⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hP)]
        simp [this]
      · have hP : ¬ Passes W (readout w n' gs) := mt hcert.mp hc
        have : ¬ CandOK M w gs b v := fun h => hc h.2.2
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_right_of_eq_false _ _ (eq_false hP)]
        simp [this]
    · have hs : ¬ ∀ f ∈ signRegs m s n, 0 ≤ W.getD f 0 := fun h =>
        hA (hfeas.mpr (hsign.mp h).2)
      have : ¬ CandOK M w gs b v := fun h => hA h.2.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]; simp [this]
  · have hs : ¬ ∀ f ∈ signRegs m s n, 0 ≤ W.getD f 0 := fun h => hpos (hsign.mp h).1
    have : ¬ CandOK M w gs b v := fun h => hpos h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]; simp [this]

end

end Prog

namespace Prog

/-- `cand_runs` with the concrete multiplier of EXT-07 (`Division.fastMultiply`). -/
theorem cand_runs_fast : ∃ (U : ℤ × ℤ → ℕ) (B : Budget),
    (∀ p, (U p : ℝ) ≤ B.soft (Division.argLength p)) ∧
    ∀ (M : Model s m) (w : RatWeights m) (gs : List (Move m)) (b : RHS s)
      {σ : Cmd.Store} {v : List ℤ}, Slots σ v → m + s ≤ v.length →
      (∀ k : Fin s, v.getD (m + k) 0 = b k) → ∀ out : ℕ,
      ∃ τ T, Slots τ (run v (candOps M w gs v.length)) ∧
        T ≤ time U v (candOps M w gs v.length) + (signRegs m s v.length).length +
          (decideCost (readout w (v.length + s * (3 * m + 4)) gs) + 1) ∧
        Cmd.Runs (candCmd Division.fastMultiply M w gs v.length out) σ T
          (Function.update τ out (decide (CandOK M w gs b v) :: τ out)) := by
  obtain ⟨U, B, hU, hB⟩ := mul_cost Division.fastMultiply
  exact ⟨U, B, hB, fun M w gs b σ v hS hn hb out => cand_runs hU M w gs b hS hn hb out⟩

end Prog

/-! ## Bridge to the public statement `AllModes` -/

section Bridge
variable (M : Model s m) (w : RatWeights m) (G : Finset (Move m))

/-- The machine part still owed by 16, EXT-17 and this ticket: one fixed program that,
from the loaded right-hand side, writes some duplicate-free listing of the reference set
within `B.soft L` steps. -/
def Implements (roots : RHS s → Fin m → List ℤ) (R : ℕ) (p : Cmd) (B : Budget) : Prop :=
  ∀ b, ∃ (T : ℕ) (τ : Cmd.Store) (l : List (Point m)), Cmd.Runs p (load b) T τ ∧
    τ 0 = (Code.point m).list.enc l ∧ l.Nodup ∧ (∀ y, y ∈ l ↔ y ∈ modes M w G roots R b) ∧
    (T : ℝ) ≤ B.soft (inputLength b)

variable {M w G}

/-- Conditional closure: the reference procedure plus an implementation give `AllModes`. -/
theorem allModes_of_implements (hG : MoveSet M G) (C : RootCover M w.toReal) {R : ℕ}
    (hR : Near M R) {p : Cmd} {B : Budget} (hp : Implements M w G C.roots R p B) :
    AllModes (bitMachine s m) M w := by
  refine ⟨p, B, fun b => ?_⟩
  obtain ⟨T, τ, l, hrun, hout, hnd, hmem, hT⟩ := hp b
  obtain ⟨n, hn, hleaf⟩ := Cmd.Runs.leaf (E := (Code.point m).list) hrun hout
  refine ⟨⟨l, n, 0⟩, hleaf, le_trans (by exact_mod_cast hn) hT, hnd, fun y => ?_⟩
  exact (hmem y).trans (mem_modes hG C hR b)

/-- The same closure with the Graver basis, the computable radius `bound M` and the fitted polynomials of 16
passed through the proved cover of EXT-17. -/
theorem allModes_of_fitPolys (P : FitPolys M w.toReal) {p : Cmd} {B : Budget}
    (hp : Implements M w (graver M) P.roots (bound M) p B) :
    AllModes (bitMachine s m) M w :=
  allModes_of_implements (moveSet_graver M) P.cover near_bound hp

/-- With the cover of tickets 16 and EXT-17, only the machine implementation remains. -/
theorem allModes_of_elim {p : Cmd} {B : Budget}
    (hp : Implements M w (graver M) (elimFitPolys M w).roots (bound M) p B) :
    AllModes (bitMachine s m) M w :=
  allModes_of_fitPolys (elimFitPolys M w) hp

end Bridge

end EntropyFiber.Modes

/-! ## The machine enumerator (closing `Implements`)

All candidates are built as one fixed list of EXT-17 expressions over the context `ctx s`:
for every support `I` and coordinate `i ∈ I`, the integer cells of EXT-17 for the eliminated
polynomial of ticket 16 (`Elim.cells`), widened by `offs (bound M)`; off the support, the
offsets alone. Every mode is one of them (`cands_cover`). Each candidate carries a sign tag:
negative exactly when it is nonnegative, satisfies `A x = b`, passes the certificate for the
Graver basis (`okInd_P`), and repeats no earlier accepted candidate. `writeEntries` writes the
tagged candidates into register 0 in the list code of `Code.point m`. -/

namespace EntropyFiber.Modes.Impl
variable {s m : ℕ}
open Roots Roots.Fast.Machine Cmd Function

theorem load_length_le {s : ℕ} (b : RHS s) (r : ℕ) : (load b r).length ≤ inputLength b := by
  cases r with
  | zero => simp
  | succ r =>
    by_cases h : r < s
    · have := length_load b
      have h2 := Finset.single_le_sum (f := fun i : Fin s => (load b (i + 1)).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨r, h⟩)
      simp only at h2
      omega
    · rw [load_beyond b (by omega)]; simp

/-- A program run from `load b`, cleaned so that only the word of register `o` remains, moved
to register 0. `W` bounds the registers written by `c`, `o` and `s`. -/
def tidy (o W : ℕ) : Cmd :=
  Cmd.copy o (W + 2) (W + 1) ;; Cmd.clear 0 ;; Division.eraseWork W ;;
    Cmd.copy (W + 2) 0 (W + 1) ;; Cmd.clear (W + 2)

def tidyAll (c : Cmd) (o W : ℕ) : Cmd := c ;; tidy o W

def single (z : ℤ) : Store := fun r => if r = 0 then intBits z else []

theorem tidy_runs {s : ℕ} {c : Cmd} {o W T : ℕ} {b : RHS s} {τ : Store} {z : ℤ}
    (hW : Division.lastWrite c ≤ W) (hs : s ≤ W) (ho : o ≤ W)
    (h : Runs c (load b) T τ) (hz : τ o = intBits z) :
    Runs (tidyAll c o W) (load b) (T + (W + 4) * (9 * (inputLength b + T) + 2)) (single z) := by
  set Lm := inputLength b + T
  have hlen : ∀ r, (τ r).length ≤ Lm := fun r =>
    (h.length_le r).trans (by have := load_length_le b r; omega)
  have hhi : ∀ r, W < r → τ r = [] := by
    intro r hr
    obtain ⟨_, _, he⟩ := h
    rw [Division.outside he (by omega), load_beyond b (by omega)]
  -- copy o → W+2
  have c1 := Cmd.copy_runs (a := o) (b := W + 2) (t := W + 1) (by omega) (by omega) (by omega) τ
    (hhi _ (by omega))
  rw [hhi (W + 2) (by omega), List.append_nil, hz] at c1
  set σ2 := update τ (W + 2) (intBits z)
  have c2 := Cmd.clear_runs 0 σ2
  set σ3 := update σ2 0 []
  have hl3 : ∀ r, (σ3 r).length ≤ Lm := by
    intro r
    simp only [σ3, σ2, update_apply]
    split_ifs
    · simp
    · rw [← hz]; exact hlen o
    · exact hlen r
  have c3 := Division.erase_runs σ3 W Lm hl3
  set σ4 := Division.erased σ3 W
  have h40 : σ4 0 = [] := by simp [σ4, Division.erased, σ3]
  have h4W : σ4 (W + 1) = [] := by
    simp [σ4, Division.erased, σ3, σ2, hhi (W + 1) (by omega)]
  have h4z : σ4 (W + 2) = intBits z := by simp [σ4, Division.erased, σ3, σ2]
  have c4 := Cmd.copy_runs (a := W + 2) (b := 0) (t := W + 1) (by omega) (by omega) (by omega) σ4
    h4W
  rw [h4z, h40, List.append_nil] at c4
  have c5 := Cmd.clear_runs (W + 2) (update σ4 0 (intBits z))
  have hfin : update (update σ4 0 (intBits z)) (W + 2) [] = single z := by
    funext r
    simp only [single, update_apply]
    by_cases r0 : r = 0
    · subst r0; simp
    by_cases r2 : r = W + 2
    · subst r2; simp
    simp only [r0, r2, ite_false]
    simp only [σ4, Division.erased, σ3, σ2, update_apply, r0, r2, ite_false, false_or]
    split_ifs with hr
    · exact hhi r hr
    · rfl
  have hall := h.seq (c1.seq (c2.seq (c3.seq (c4.seq c5))))
  rw [hfin] at hall
  refine hall.mono ?_
  have e1 : (τ o).length ≤ Lm := hlen o
  have e2 : (σ2 0).length ≤ Lm := by
    rw [show σ2 0 = τ 0 from update_of_ne (by omega) _ _]; exact hlen 0
  have e3 : (update σ4 0 (intBits z) (W + 2)).length ≤ Lm := by
    rw [update_of_ne (by omega), h4z, ← hz]; exact hlen o
  rw [hz] at e1
  nlinarith

/-- Context of the enumerator: registers `1, …, s` hold `b`, register 0 is the output. -/
noncomputable def ctx (s : ℕ) : Context (RHS s) where
  product := Division.fastMultiply
  divide := Bridge.floor Division.fastMultiply
  L b := max 1 (inputLength b)
  positive _ := le_max_left _ _
  base := s + 1
  valid b σ := ∀ r : Fin s, σ (r + 1) = intBits (b r)
  frame := by
    intro b σ τ h hv r
    rw [hv _ (by omega), h r]

/-- Copy `b` into the block starting at `k` (registers `k+1, …`), scratch register `t`. -/
def loadCopy (k t : ℕ) : ℕ → Cmd
  | 0 => .skip
  | n + 1 => loadCopy k t n ;; Cmd.copy (n + 1) (k + 1 + n) t

def part {s : ℕ} (σ : Store) (b : RHS s) (k n : ℕ) : Store :=
  fun r => if r < k then σ r else if r - k ≤ n then load b (r - k) else []

theorem loadCopy_runs {s k t : ℕ} (b : RHS s) (σ : Store) (hk : s + 1 ≤ k) (ht : k + s < t)
    (hv : (ctx s).valid b σ) (hf : Free k σ) :
    ∀ n ≤ s, Runs (loadCopy k t n) σ (n * (9 * inputLength b + 2)) (part σ b k n)
  | 0, _ => by
    have : part σ b k 0 = σ := by
      funext r
      simp only [part]
      split_ifs with h1 h2
      · rfl
      · have : r = k := by omega
        subst this; rw [hf _ le_rfl]; simp
      · rw [hf r (by omega)]
    rw [this, zero_mul]; exact Runs.skip
  | n + 1, hn => by
    have ih := loadCopy_runs b σ hk ht hv hf n (by omega)
    have hsrc : part σ b k n (n + 1) = intBits (b ⟨n, by omega⟩) := by
      simp only [part, show n + 1 < k by omega, ite_true]
      exact hv ⟨n, by omega⟩
    have htmp : part σ b k n t = [] := by
      simp only [part, show ¬ t < k by omega, ite_false]
      exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    have hc := Cmd.copy_runs (a := n + 1) (b := k + 1 + n) (t := t) (by omega) (by omega)
      (by omega) (part σ b k n) htmp
    have hdst : part σ b k n (k + 1 + n) = [] := by
      simp only [part, show ¬ k + 1 + n < k by omega, ite_false]
      exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    rw [hsrc, hdst, List.append_nil] at hc
    have he : update (part σ b k n) (k + 1 + n) (intBits (b ⟨n, by omega⟩)) =
        part σ b k (n + 1) := by
      funext r
      by_cases hr : r = k + 1 + n
      · subst hr
        simp only [update_self, part, show ¬ k + 1 + n < k by omega, ite_false,
          show k + 1 + n - k = n + 1 by omega]
        simp [load, show n < s by omega]
      · rw [update_of_ne hr]
        simp only [part]
        split_ifs <;> first | rfl | omega
    rw [he] at hc
    refine (ih.seq hc).mono ?_
    have : (intBits (b ⟨n, by omega⟩)).length ≤ inputLength b := by
      have := load_length_le b (n + 1)
      rwa [show load b (n + 1) = intBits (b ⟨n, by omega⟩) by simp [load, show n < s by omega]]
        at this
    rw [Nat.add_mul, one_mul]; omega

theorem part_full {s : ℕ} (σ : Store) (b : RHS s) (k : ℕ) :
    part σ b k s = graft (fun i => k + i) (load b) σ := by
  funext r
  rw [Division.graft_block]
  simp only [part]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact (load_beyond b (by omega)).symm

/-- A program from `load b` writing `f b` on register `o`, as an EXT-17 expression. -/
noncomputable def blackbox {s : ℕ} (c : Cmd) (o W : ℕ) (f : RHS s → ℤ)
    (hW : Division.lastWrite c ≤ W) (hs : s ≤ W) (ho : o ≤ W)
    (hrun : ∃ D : Budget, ∀ b, ∃ (T : ℕ) (τ : Store), (T : ℝ) ≤ D.soft (inputLength b) ∧
      Runs c (load b) T τ ∧ τ o = intBits (f b))
    (hw : Linear (ctx s) (fun b => width (f b))) : Expr (ctx s) f where
  code k := loadCopy k (k + W + 1) s ;; (tidyAll c o W).rename (fun i => k + i)
  size := hw
  runs k hk := by
    obtain ⟨D, hD⟩ := hrun
    change s + 1 ≤ k at hk
    set K := W + 4
    refine ⟨(D.scale (9 * K + 1) (by positivity)).join
      (Budget.unit.scale (11 * s + 11 * K + 1) (by positivity)), fun b σ hv hf => ?_⟩
    obtain ⟨T, τ, hT, hr, ho'⟩ := hD b
    have h1 := loadCopy_runs (t := k + W + 1) b σ hk (by omega) hv hf s le_rfl
    rw [part_full] at h1
    have hin : Injective (fun i => k + i) := fun _ _ => Nat.add_left_cancel
    have h2 := (tidy_runs hW hs ho hr ho').rename hin σ
    have hfin : graft (fun i => k + i) (single (f b)) σ = update σ k (intBits (f b)) := by
      funext r
      rw [Division.graft_block]
      by_cases hr : r = k
      · subst hr; simp [single]
      rw [update_of_ne hr]
      simp only [single]
      split_ifs <;> first | rfl | omega | exact (hf r (by omega)).symm
    rw [hfin] at h2
    refine ⟨_, ?_, h1.seq h2⟩
    set L := inputLength b
    set L' := (ctx s).L b
    have hL : (L : ℝ) ≤ L' := by exact_mod_cast le_max_right 1 L
    have hL1 : (1 : ℝ) ≤ L' := by exact_mod_cast le_max_left 1 L
    have hDT : (T : ℝ) ≤ D.soft L' := hT.trans (D.soft_mono (le_max_right _ _))
    have hsum := (D.scale (9 * K + 1) (by positivity)).soft_add_le
      (Budget.unit.scale (11 * s + 11 * K + 1) (by positivity)) L'
    rw [Budget.soft_scale, Budget.soft_scale, Budget.soft_unit] at hsum
    refine le_trans ?_ hsum
    have hKW : ((W : ℝ) + 4) = K := by simp [K]
    push_cast
    rw [hKW]
    have hK : (0 : ℝ) ≤ K := by positivity
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have a1 := mul_le_mul_of_nonneg_left hL hs0
    have a2 := mul_le_mul_of_nonneg_left hL1 hs0
    have a3 := mul_le_mul_of_nonneg_left hL hK
    have a4 := mul_le_mul_of_nonneg_left hDT hK
    have a5 := mul_le_mul_of_nonneg_left hL1 hK
    nlinarith

/-! ### Products of lists over `Fin n` -/

def piList {β : Type} : (n : ℕ) → (Fin n → List β) → List (Fin n → β)
  | 0, _ => [Fin.elim0]
  | n + 1, L => (L 0).flatMap fun a => (piList n fun i => L i.succ).map (Fin.cons a)

theorem mem_piList {β : Type} : ∀ (n : ℕ) (L : Fin n → List β) (f : Fin n → β),
    f ∈ piList n L ↔ ∀ i, f i ∈ L i
  | 0, L, f => by
    simp only [piList, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, L, f => by
    simp only [piList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, g, hg, rfl⟩ i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using (mem_piList n _ g).mp hg i
    · intro h
      refine ⟨f 0, h 0, Fin.tail f, (mem_piList n _ _).mpr fun i => h i.succ, ?_⟩
      exact Fin.cons_self_tail f


/-! ### The polynomials of ticket 16 together with their command -/

open Polynomial Circuits in
/-- Ticket 16 for support `I` and local index `j`, with its command, output registers and
budget fixed before `b`. -/
structure Elim (M : Model s m) (w : RatWeights m) (I : Finset (Fin m)) (j : Fin I.card) where
  D : ℕ
  H : ℕ
  cmd : Cmd
  out : Fin (D + 1) → ℕ
  budget : Budget
  Q : RHS s → Polynomial ℤ
  nonzero : ∀ b, Q b ≠ 0
  degree_le : ∀ b, (Q b).natDegree ≤ D
  vanishes : ∀ b (F : Face M b), F.I = I → ∀ f : Fit F w.toReal, aeval (f.a (listed I j)) (Q b) = 0
  runs : ∀ b, ∃ (T : ℕ) (σ : Store), (T : ℝ) ≤ budget.soft (inputLength b) ∧
    Runs cmd (load b) T σ ∧ ∀ d : Fin (D + 1), σ (out d) = intBits ((Q b).coeff d.val) ∧
      (intBits ((Q b).coeff d.val)).length ≤ H * inputLength b

theorem elim_nonempty (M : Model s m) (w : RatWeights m) (I : Finset (Fin m)) (j : Fin I.card) :
    Nonempty (Elim M w I j) := by
  obtain ⟨D, H, c, out, budget, _, h⟩ :=
    ElimCost.fitPolynomial (Classical.choice (FitSystem.basis_exists M I)) w j
  choose Q T σ hq _ hd hv hT hr hc using h
  exact ⟨⟨D, H, c, out, budget, Q, hq, hd, fun b F hF f => (hv b hF f).2,
    fun b => ⟨T b, σ b, hT b, hr b, hc b⟩⟩⟩

noncomputable def elim (M : Model s m) (w : RatWeights m) (I : Finset (Fin m)) (j : Fin I.card) :
    Elim M w I j := (elim_nonempty M w I j).some

variable {M : Model s m} {w : RatWeights m} {I : Finset (Fin m)} {j : Fin I.card}

/-- Register bound for the command of `E`. -/
def Elim.W (E : Elim M w I j) : ℕ :=
  Division.lastWrite E.cmd + s + Finset.univ.sup E.out

/-- Coefficient `d` of the fitted polynomial as an expression on `b`. -/
noncomputable def Elim.coef (E : Elim M w I j) (d : Fin (E.D + 1)) :
    Expr (ctx s) (fun b => (E.Q b).coeff d.val) :=
  blackbox E.cmd (E.out d) E.W _ (by unfold Elim.W; omega) (by unfold Elim.W; omega)
    (by have := Finset.le_sup (f := E.out) (Finset.mem_univ d); unfold Elim.W; omega)
    ⟨E.budget, fun b => by
      obtain ⟨T, σ, hT, hr, hc⟩ := E.runs b
      exact ⟨T, σ, hT, hr, (hc d).1⟩⟩
    ⟨E.H, fun b => by
      obtain ⟨_, _, _, _, hc⟩ := E.runs b
      refine (hc d).2.trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩

/-- The dense coefficient vector handed to EXT-17. -/
noncomputable def Elim.vec (E : Elim M w I j) :
    Vector (ctx s) (E.D + 1) (fun b => Fast.coeffs (Fast.Port.coefficients E.D (E.Q b))) where
  get i hi := (E.coef ⟨i, hi⟩).congr fun _ => (Fast.Port.coeff_at _ _ i hi).symm

/-- The integer cells of EXT-17 for this polynomial, as a batch of expressions. -/
noncomputable def Elim.cells (E : Elim M w I j) :
    Batch (ctx s) (fun b => Fast.output E.D (Fast.coeffs (Fast.Port.coefficients E.D (E.Q b)))) :=
  E.vec.outputExpr

open Polynomial Circuits in
/-- Every fit of a face with support `I` has its coordinate `listed I j` in a cell. -/
theorem Elim.covers (E : Elim M w I j) (b : RHS s) (F : Face M b) (hF : F.I = I)
    (f : Fit F w.toReal) :
    ∃ t ∈ E.cells.items, (t.val b : ℝ) ≤ f.a (listed I j) ∧ f.a (listed I j) ≤ t.val b + 1 := by
  obtain ⟨hp, he⟩ := Fast.Port.coefficients_spec E.D (E.Q b) (E.nonzero b) (E.degree_le b)
  have hd : (realPoly (Fast.Port.coefficients E.D (E.Q b))).natDegree ≤ E.D := by
    rw [he]; exact E.degree_le b
  rw [← Fast.dense_real E.D _ hd] at hp
  have hz : (Fast.dense (E.D + 1) (Fast.coeffs (Fast.Port.coefficients E.D (E.Q b)))).eval
      (f.a (listed I j)) = 0 := by
    rw [Fast.dense_real E.D _ hd, Fast.Port.coefficients_real _ _ (E.degree_le b), eval_map,
      ← aeval_def]
    exact E.vanishes b F hF f
  obtain ⟨r, hr, h1, h2⟩ := Fast.output_hits E.D _ hp _ hz
  rw [← E.cells.values b, List.mem_map] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  exact ⟨t, ht, h1, h2⟩


/-! ### Candidates: the widened cells of every support -/

/-- Offsets `-R, …, R+1`. -/
def offs (R : ℕ) : List ℤ := List.map (fun u : ℕ => (u : ℤ) - (R : ℤ)) (List.range (2 * R + 2))

theorem mem_offs {R : ℕ} {c : ℤ} (h1 : -(R : ℤ) ≤ c) (h2 : c ≤ R + 1) : c ∈ offs R := by
  unfold offs
  refine List.mem_map.mpr ⟨(c + R).toNat, List.mem_range.mpr ?_, ?_⟩
  · have : (c + R).toNat ≤ 2 * R + 1 := by omega
    omega
  · omega

variable (M w) in
open Classical Circuits in
/-- Choices on axis `i` for support `I`: a cell left end plus an offset, or an offset alone off
the support. -/
noncomputable def axisTerms (R : ℕ) (I : Finset (Fin m)) (i : Fin m) : List (Term (ctx s)) :=
  if h : i ∈ I then
    (elim M w I (listed_surj h).choose).cells.items.flatMap fun t =>
      (offs R).map fun c => ⟨_, t.program.add (Expr.const _ c)⟩
  else (offs R).map fun c => ⟨_, Expr.const _ c⟩

variable (M w) in
/-- All candidates, over all supports. -/
noncomputable def cands (R : ℕ) : List (Fin m → Term (ctx s)) :=
  (Finset.univ : Finset (Finset (Fin m))).toList.flatMap fun I => piList m (axisTerms M w R I)

open Classical Circuits in
/-- Every mode is the value of some candidate. -/
theorem cands_cover (b : RHS s) {y : Point m} (hy : IsMode M w.toReal b y) :
    ∃ c ∈ cands M w (bound M), ∀ i, (c i).val b = y i := by
  have hv : (M.vertices b).Nonempty := by
    by_contra h
    have he := Model.fiber_empty_of_infeasible (Finset.not_nonempty_iff_eq_empty.mp h)
    have h1 := hy.1
    rw [he] at h1
    exact Finset.notMem_empty _ h1
  let F := M.face b hv
  let f := F.fit w.toReal
  set I := M.active b
  have hFI : F.I = I := Model.face_unique F
  set R := bound M
  have hnear := near_bound w.toReal b F f y hy
  have hax : ∀ i, ∃ t ∈ axisTerms M w R I i, t.val b = y i := by
    intro i
    have hn := abs_lt.mp (hnear i)
    by_cases hi : i ∈ I
    · set j := (listed_surj hi).choose
      have hj : listed I j = i := (listed_surj hi).choose_spec
      obtain ⟨t, ht, h1, h2⟩ := (elim M w I j).covers b F hFI f
      rw [hj] at h1 h2
      have hc : y i - t.val b ∈ offs R := by
        apply mem_offs
        · have : ((t.val b : ℤ) : ℝ) - R < ((y i : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.mp (by simpa using this : ((t.val b - R : ℤ) : ℝ) < ((y i : ℤ) : ℝ))
          omega
        · have : ((y i : ℤ) : ℝ) < ((t.val b + 1 + R : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.mp this
          omega
      refine ⟨⟨_, t.program.add (Expr.const _ (y i - t.val b))⟩, ?_, by simp⟩
      simp only [axisTerms, hi, dite_true]
      exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨_, hc, rfl⟩⟩
    · have h0 : f.a i = 0 := f.zero_off (hFI ▸ hi)
      rw [h0] at hn
      have hc : (y i : ℤ) ∈ offs R := by
        apply mem_offs
        · omega
        · have : ((y i : ℤ) : ℝ) < ((R : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.mp this
          omega
      refine ⟨⟨_, Expr.const _ (y i : ℤ)⟩, ?_, rfl⟩
      simp only [axisTerms, hi, dite_false]
      exact List.mem_map.mpr ⟨_, hc, rfl⟩
  choose c hc hcv using hax
  refine ⟨c, ?_, hcv⟩
  simp only [cands, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨I, (mem_piList m _ c).mpr hc⟩


/-! ### Indicators: propositions decided by expressions with values 0 and 1 -/

section Ind
open Classical
variable {α : Type} {G : Context α}

/-- An expression with value 1 exactly when `P` holds, and 0 otherwise. -/
structure Ind (G : Context α) where
  P : α → Prop
  e : Expr G (fun x => if P x then 1 else 0)

noncomputable def Ind.leZero {f : α → ℤ} (p : Expr G f) : Ind G :=
  ⟨fun x => f x ≤ 0, (p.ifNonpos (Expr.const _ 1) (Expr.const _ 0)).congr fun x => by
    by_cases h : f x ≤ 0 <;> simp [h]⟩

noncomputable def Ind.true (G : Context α) : Ind G :=
  ⟨fun _ => True, (Expr.const _ 1).congr fun _ => by simp⟩

noncomputable def Ind.and (p q : Ind G) : Ind G :=
  ⟨fun x => p.P x ∧ q.P x, (p.e.mul q.e).congr fun x => by
    by_cases h : p.P x <;> by_cases h' : q.P x <;> simp [h, h']⟩

noncomputable def Ind.not (p : Ind G) : Ind G :=
  ⟨fun x => ¬ p.P x, ((Expr.const _ 1).sub p.e).congr fun x => by
    by_cases h : p.P x <;> simp [h]⟩

noncomputable def Ind.imp (p q : Ind G) : Ind G :=
  ⟨fun x => p.P x → q.P x, (p.and q.not).not.e.congr fun x => by
    by_cases h : p.P x <;> by_cases h' : q.P x <;> simp [Ind.and, Ind.not, h, h']⟩

noncomputable def Ind.all : List (Ind G) → Ind G
  | [] => Ind.true G
  | p :: ps => p.and (Ind.all ps)

theorem Ind.all_P : ∀ (ps : List (Ind G)) (x : α), (Ind.all ps).P x ↔ ∀ p ∈ ps, p.P x
  | [], _ => by simp [Ind.all, Ind.true]
  | p :: ps, x => by simp [Ind.all, Ind.and, Ind.all_P ps x]

/-- `-1` when `P` holds, `1` otherwise: negative tags are written. -/
noncomputable def Ind.tag (p : Ind G) : Expr G (fun x => if p.P x then -1 else 1) :=
  ((Expr.const _ 1).sub ((Expr.const _ 2).mul p.e)).congr fun x => by
    by_cases h : p.P x <;> simp [h]

end Ind

/-! ### The acceptance test of a candidate -/

section Accept
open Classical

/-- Coordinate values of a candidate, extended by zero. -/
def vals (c : Fin m → Term (ctx s)) (b : RHS s) : ℕ → ℤ :=
  fun i => if h : i < m then (c ⟨i, h⟩).val b else 0

noncomputable def valE (c : Fin m → Term (ctx s)) (i : ℕ) : Expr (ctx s) (fun b => vals c b i) :=
  if h : i < m then (c ⟨i, h⟩).program.congr fun b => by simp [vals, h]
  else (Expr.const _ 0).congr fun b => by simp [vals, h]

noncomputable def termE (c : Fin m → Term (ctx s)) :
    (t : Prog.Term) → Expr (ctx s) (fun b => Prog.Term.value (vals c b) t)
  | .const k => (Expr.const _ (k : ℤ)).congr fun _ => rfl
  | .plus i k => ((valE c i).add (Expr.const _ (k : ℤ))).congr fun _ => rfl
  | .minus i k => ((valE c i).sub (Expr.const _ (k : ℤ))).congr fun _ => rfl

noncomputable def prodE (c : Fin m → Term (ctx s)) :
    (l : List Prog.Term) → Expr (ctx s) (fun b => (l.map (Prog.Term.value (vals c b))).prod)
  | [] => (Expr.const _ 1).congr fun _ => rfl
  | t :: l => ((termE c t).mul (prodE c l)).congr fun _ => by simp

/-- Sum `Σ_{i<n} a i · x_i` as an expression. -/
noncomputable def linE (c : Fin m → Term (ctx s)) (a : ℕ → ℤ) :
    (n : ℕ) → Expr (ctx s) (fun b => ∑ i ∈ Finset.range n, a i * vals c b i)
  | 0 => (Expr.const _ 0).congr fun _ => by simp
  | n + 1 => ((linE c a n).add ((Expr.const _ (a n)).mul (valE c n))).congr fun _ => by
      simp [Finset.sum_range_succ]

/-- Register `k+1` holds `b k`. -/
noncomputable def rhsE (k : Fin s) : Expr (ctx s) (fun b => b k) :=
  Expr.read _ _ (k + 1) (by change k.val + 1 < s + 1; omega) (fun b σ hv => hv k)
    ⟨1, fun b => by
      have := load_length_le b (k + 1)
      simp only [load_succ] at this
      simp only [width, one_mul]
      exact this.trans (le_max_right _ _)⟩

/-- The test: nonnegative, `A v = b`, and the certificate for every move of `gs`. -/
noncomputable def okInd (M : Model s m) (w : RatWeights m) (gs : List (Move m))
    (c : Fin m → Term (ctx s)) : Ind (ctx s) :=
  (Ind.all ((List.finRange m).map fun i => Ind.leZero (c i).program.neg)).and <|
  (Ind.all ((List.finRange s).map fun k : Fin s => Ind.leZero
    ((linE c (Prog.aAt M k.val) m).sub (rhsE k)).abs)).and <|
  Ind.all (gs.map fun g =>
    (Ind.all ((List.finRange m).map fun i =>
      Ind.leZero ((c i).program.add (Expr.const _ (g i))).neg)).imp
    (Ind.leZero ((prodE c (Prog.allNum w g)).sub (prodE c (Prog.allDen w g)))))

/-- The point read from a candidate. -/
def pt (c : Fin m → Term (ctx s)) (b : RHS s) : Point m := fun i => ((c i).val b).toNat

theorem okInd_P (M : Model s m) (w : RatWeights m) (gs : List (Move m))
    (c : Fin m → Term (ctx s)) (b : RHS s) :
    (okInd M w gs c).P b ↔ (∀ i, 0 ≤ (c i).val b) ∧ M.feasible b (pt c b) ∧
      certified w gs.toFinset (pt c b) := by
  set v : Fin m → ℤ := fun i => (c i).val b
  have e1 : (Ind.all ((List.finRange m).map fun i => Ind.leZero (c i).program.neg)).P b ↔
      ∀ i, 0 ≤ v i := by
    rw [Ind.all_P]
    simp [Ind.leZero, v]
  have hvals : ∀ (hn : ∀ i, 0 ≤ v i), vals c b = Prog.inputs (pt c b) := by
    intro hn
    funext i
    by_cases h : i < m
    · simpa [vals, Prog.inputs, pt, h] using hn ⟨i, h⟩
    · simp [vals, Prog.inputs, h]
  have hpt : ∀ (hn : ∀ i, 0 ≤ v i) i, ((pt c b i : ℕ) : ℤ) = v i := fun hn i => by
    simp [pt, Int.toNat_of_nonneg (hn i), v]
  have e2 : ∀ (hn : ∀ i, 0 ≤ v i),
      (Ind.all ((List.finRange s).map fun k : Fin s => Ind.leZero
        ((linE c (Prog.aAt M k.val) m).sub (rhsE k)).abs)).P b ↔ M.feasible b (pt c b) := by
    intro hn
    rw [Ind.all_P]
    have row : ∀ k : Fin s, (M.A.mulVec fun i => ((pt c b i : ℕ) : ℤ)) k =
        ∑ i ∈ Finset.range m, Prog.aAt M k i * vals c b i := by
      intro k
      rw [Matrix.mulVec, dotProduct,
        ← Fin.sum_univ_eq_sum_range (fun i => Prog.aAt M k i * vals c b i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpt hn i]
      simp [Prog.aAt, vals, v]
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Ind.leZero, abs_nonpos_iff, sub_eq_zero]
    unfold Model.feasible
    constructor
    · intro h; funext k; rw [row]; exact h k
    · intro h k; rw [← row, h]
  have e3 : ∀ (hn : ∀ i, 0 ≤ v i),
      (Ind.all (gs.map fun g =>
        (Ind.all ((List.finRange m).map fun i =>
          Ind.leZero ((c i).program.add (Expr.const _ (g i))).neg)).imp
        (Ind.leZero ((prodE c (Prog.allNum w g)).sub (prodE c (Prog.allDen w g)))))).P b ↔
      certified w gs.toFinset (pt c b) := by
    intro hn
    rw [Ind.all_P, certified_iff_cleared]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      List.mem_toFinset, Ind.imp, Ind.all_P, List.mem_finRange, true_and,
      forall_apply_eq_imp_iff, Ind.leZero, neg_nonpos, sub_nonpos]
    refine forall₂_congr fun g _ => ?_
    have hf : (∀ i, 0 ≤ (c i).val b + g i) ↔ Graver.stepFeasible (pt c b) g := by
      unfold Graver.stepFeasible
      exact forall_congr' fun i => by rw [hpt hn i]
    rw [hf]
    refine imp_congr_right fun hs => ?_
    rw [hvals hn, Prog.allNum_value w _ g hs, Prog.allDen_value]
    exact_mod_cast Iff.rfl
  change (_ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hn := e1.mp h1
    exact ⟨hn, (e2 hn).mp h2, (e3 hn).mp h3⟩
  · rintro ⟨hn, h2, h3⟩
    exact ⟨e1.mpr hn, (e2 hn).mpr h2, (e3 hn).mpr h3⟩

end Accept


/-- Each element with the list of the elements before it. -/
def withPrev {β : Type} : List β → List (List β × β)
  | [] => []
  | x :: xs => ([], x) :: (withPrev xs).map fun pc => (x :: pc.1, pc.2)

open Classical in
noncomputable def outS {β γ : Type} (ok : β → Prop) (key : β → γ) (S : γ → Prop) (xs : List β) :
    List γ :=
  (withPrev xs).filterMap fun pc =>
    if ok pc.2 ∧ ¬ S (key pc.2) ∧ ∀ z ∈ pc.1, ok z → key z ≠ key pc.2 then some (key pc.2)
    else none

theorem outS_spec {β γ : Type} (ok : β → Prop) (key : β → γ) :
    ∀ (xs : List β) (S : γ → Prop), (outS ok key S xs).Nodup ∧
      ∀ k, k ∈ outS ok key S xs ↔ ¬ S k ∧ ∃ y ∈ xs, ok y ∧ key y = k
  | [], S => by simp [outS, withPrev]
  | x :: xs, S => by
    classical
    set S' : γ → Prop := fun k => S k ∨ (ok x ∧ key x = k)
    obtain ⟨ih1, ih2⟩ := outS_spec ok key xs S'
    have htail : ((withPrev xs).map fun pc => (x :: pc.1, pc.2)).filterMap (fun pc =>
        if ok pc.2 ∧ ¬ S (key pc.2) ∧ ∀ z ∈ pc.1, ok z → key z ≠ key pc.2 then some (key pc.2)
        else none) = outS ok key S' xs := by
      rw [List.filterMap_map, outS]
      refine List.filterMap_congr fun pc _ => ?_
      simp only [Function.comp, List.mem_cons, forall_eq_or_imp, S']
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun h => h.elim h2 fun h' => h3 h'.1 h'.2, h4⟩
      · rintro ⟨h1, h2, h4⟩
        exact ⟨h1, fun h => h2 (Or.inl h), fun h e => h2 (Or.inr ⟨h, e⟩), h4⟩
    have hout : outS ok key S (x :: xs) =
        (if ok x ∧ ¬ S (key x) then [key x] else []) ++ outS ok key S' xs := by
      rw [outS, withPrev, List.filterMap_cons, htail]
      simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
      split_ifs <;> rfl
    rw [hout]
    refine ⟨?_, fun k => ?_⟩
    · split_ifs with h
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih1⟩
        exact ((ih2 _).mp hm).1 (Or.inr ⟨h.1, rfl⟩)
      · exact ih1
    · rw [List.mem_append, ih2]
      simp only [S', List.mem_cons]
      split_ifs with h
      · simp only [List.mem_singleton]
        constructor
        · rintro (rfl | ⟨h1, y, hy, hok, rfl⟩)
          · exact ⟨h.2, x, Or.inl rfl, h.1, rfl⟩
          · exact ⟨fun h' => h1 (Or.inl h'), y, Or.inr hy, hok, rfl⟩
        · rintro ⟨hS, y, rfl | hy, hok, rfl⟩
          · exact Or.inl rfl
          · by_cases e : key x = key y
            · exact Or.inl e.symm
            · exact Or.inr ⟨fun h' => h'.elim hS fun h'' => e h''.2, y, hy, hok, rfl⟩
      · simp only [List.not_mem_nil, false_or]
        constructor
        · rintro ⟨h1, y, hy, hok, rfl⟩
          exact ⟨fun h' => h1 (Or.inl h'), y, Or.inr hy, hok, rfl⟩
        · rintro ⟨hS, y, rfl | hy, hok, rfl⟩
          · exact absurd ⟨hok, hS⟩ h
          · refine ⟨fun h' => h'.elim hS fun h'' => ?_, y, hy, hok, rfl⟩
            exact h ⟨h''.1, h''.2 ▸ hS⟩

open Roots Roots.Fast.Machine Cmd Function
/-- Like EXT-17's `emit`, without the sign bit and the list flag: register 0 gains
`nat.enc |z|`. -/
def emitNat (k : ℕ) := pop k ;; drain k (k+1) ;; push 0 false ;; wrapLoop (k+1)

theorem emitNat_runs (k : ℕ) (hk : 0 < k) (σ : Store) (hf : Free k σ) (z : ℤ) :
    Runs (emitNat k) (update σ k (intBits z)) (9 * width z + 4)
      (update σ 0 (Code.nat.enc z.natAbs ++ σ 0)) := by
  have h₀ := Runs.pop (σ := update σ k (intBits z)) (r := k)
  rw [update_self, update_idem] at h₀
  simp only [intBits, List.tail_cons] at h₀
  have h₁ := drain_runs (a := k) (b := k+1) (by omega) (update σ k (natBits z.natAbs))
  have hz : update σ k [] = σ := by rw [← hf k le_rfl,update_eq_self]
  rw [update_self,update_idem,hz,update_of_ne (by omega : k+1 ≠ k),
    hf _ (by omega),List.append_nil] at h₁
  have h₂ := Runs.push (σ := update σ (k+1) (natBits z.natAbs).reverse) (r := 0) (a := false)
  rw [update_of_ne (by omega : 0 ≠ k+1)] at h₂
  have h₃ := wrap_runs (k+1) (by omega) σ (natBits z.natAbs).reverse [] (σ 0)
  have he : update σ (k+1) [] = σ := by rw [← hf _ (by omega : k ≤ k+1),update_eq_self]
  rw [two,two,he,List.reverse_reverse,List.append_nil,List.length_reverse] at h₃
  refine (h₀.seq (h₁.seq (h₂.seq h₃))).mono ?_
  unfold width
  rw [length_intBits]
  have := length_natBits z.natAbs
  omega


section Write
variable {α : Type} (G : Context α)

def emitCoords : List (Term G) → Cmd
  | [] => .skip
  | t :: ts => emitCoords ts ;; t.program.code G.base ;; emitNat G.base

def coordBits (x : α) (ts : List (Term G)) : List Bool :=
  (ts.map fun t => Code.nat.enc (t.val x).natAbs).flatten

variable {G}

theorem emitCoords_runs (hG : 0 < G.base)
    (hout : ∀ x σ w, G.valid x σ → G.valid x (update σ 0 w)) :
    ∀ ts : List (Term G), ∃ B : Budget, ∀ x σ, G.valid x σ → Free G.base σ →
      ∃ t : ℕ, (t : ℝ) ≤ B.soft (G.L x) ∧
        Runs (emitCoords G ts) σ t (update σ 0 (coordBits G x ts ++ σ 0))
  | [] => ⟨Budget.unit, fun x σ _ _ => ⟨0, by simp [Budget.soft_unit], by
      simpa [emitCoords, coordBits] using (Runs.skip (σ := σ))⟩⟩
  | t :: ts => by
    obtain ⟨P, hP⟩ := emitCoords_runs hG hout ts
    obtain ⟨Q, hQ⟩ := t.program.runs G.base le_rfl
    obtain ⟨B, hB⟩ := ((t.program.size.scale 9).add (Linear.const G 4)).time
    refine ⟨P.join (Q.join B), fun x σ hv hf => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hP x σ hv hf
    set tail := coordBits G x ts ++ σ 0
    have hv' := hout x σ tail hv
    have hf' : Free G.base (update σ 0 tail) := by
      intro i hi
      rw [update_of_ne (by omega : i ≠ 0), hf i hi]
    obtain ⟨v, hv₁, hv₂⟩ := hQ x _ hv' hf'
    have hh := emitNat_runs _ hG _ hf' (t.val x)
    rw [update_self, update_idem] at hh
    refine ⟨_, ?_, (hu'.seq (hv₂.seq hh)).congr ?_⟩
    · rw [Nat.cast_add, Nat.cast_add]
      exact (add_le_add hu ((add_le_add hv₁ (hB x)).trans
        (Q.soft_add_le B _))).trans (P.soft_add_le _ _)
    · simp only [coordBits, List.map_cons, List.flatten_cons, List.append_assoc, tail]

/-- One entry: write the coordinates when the tag is negative. -/
def entryCmd (tag : Term G) (cs : List (Term G)) : Cmd :=
  tag.program.code G.base ;;
    .branch G.base .skip (Cmd.clear G.base)
      (Cmd.clear G.base ;; emitCoords G cs ;; .push 0 true)

open Classical in
noncomputable def contrib (x : α) (e : Term G × List (Term G)) : List Bool :=
  if e.1.val x < 0 then true :: coordBits G x e.2 else []

theorem entry_runs (hG : 0 < G.base)
    (hout : ∀ x σ w, G.valid x σ → G.valid x (update σ 0 w)) (e : Term G × List (Term G)) :
    ∃ B : Budget, ∀ x σ, G.valid x σ → Free G.base σ →
      ∃ t : ℕ, (t : ℝ) ≤ B.soft (G.L x) ∧
        Runs (entryCmd e.1 e.2) σ t (update σ 0 (contrib x e ++ σ 0)) := by
  obtain ⟨P, hP⟩ := e.1.program.runs G.base le_rfl
  obtain ⟨Q, hQ⟩ := emitCoords_runs hG hout e.2
  obtain ⟨B, hB⟩ := ((e.1.program.size.scale 2).add (Linear.const G 3)).time
  refine ⟨P.join (Q.join B), fun x σ hv hf => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hP x σ hv hf
  have hc := clear_runs G.base (update σ G.base (intBits (e.1.val x)))
  rw [update_self, update_idem, ← hf _ le_rfl, update_eq_self] at hc
  obtain ⟨u, hu, hu'⟩ := hQ x σ hv hf
  have hbound : ∀ u' : ℕ, (u' : ℝ) ≤ Q.soft (G.L x) →
      ((t + ((2 * width (e.1.val x) + 1 + (u' + 1)) + 1) : ℕ) : ℝ) ≤
        (P.join (Q.join B)).soft (G.L x) := by
    intro u' hu''
    have := (add_le_add ht ((add_le_add hu'' (hB x)).trans (Q.soft_add_le B _))).trans
      (P.soft_add_le _ _)
    push_cast at this ⊢
    linarith
  by_cases hneg : e.1.val x < 0
  · refine ⟨t + ((2 * width (e.1.val x) + 1 + (u + 1)) + 1), hbound u hu,
      ht'.seq (Runs.branch ?_)⟩
    rw [update_self]
    have hsel : Cmd.select (intBits (e.1.val x)) Cmd.skip (Cmd.clear G.base)
        (Cmd.clear G.base ;; emitCoords G e.2 ;; Cmd.push 0 true) =
        (Cmd.clear G.base ;; emitCoords G e.2 ;; Cmd.push 0 true) := by
      simp [intBits, Cmd.select, hneg]
    rw [hsel]
    have h3 := Runs.push (σ := update σ 0 (coordBits G x e.2 ++ σ 0)) (r := 0) (a := true)
    rw [update_self, update_idem] at h3
    have hall := hc.seq (hu'.seq h3)
    simp only [contrib, hneg, ite_true, List.cons_append]
    exact hall
  · refine ⟨t + ((2 * width (e.1.val x) + 1 + (0 + 1)) + 1), hbound 0 (by rw [Nat.cast_zero]; exact Q.soft_nonneg _),
      ht'.seq (Runs.branch ?_)⟩
    rw [update_self]
    have hsel : Cmd.select (intBits (e.1.val x)) Cmd.skip (Cmd.clear G.base)
        (Cmd.clear G.base ;; emitCoords G e.2 ;; Cmd.push 0 true) = Cmd.clear G.base := by
      simp [intBits, Cmd.select, hneg]
    rw [hsel]
    have he : update σ 0 (contrib x e ++ σ 0) = σ := by
      simp only [contrib, hneg, ite_false, List.nil_append, update_eq_self]
    rw [he]
    exact hc.mono (by simp only [width]; omega)

def writeEntries : List (Term G × List (Term G)) → Cmd
  | [] => .push 0 false
  | e :: es => writeEntries es ;; entryCmd e.1 e.2

theorem writeEntries_runs (hG : 0 < G.base)
    (hout : ∀ x σ w, G.valid x σ → G.valid x (update σ 0 w)) :
    ∀ es : List (Term G × List (Term G)), ∃ B : Budget, ∀ x σ, G.valid x σ →
      Free G.base σ → σ 0 = [] → ∃ t : ℕ, (t : ℝ) ≤ B.soft (G.L x) ∧
        Runs (writeEntries es) σ t (update σ 0 ((es.map (contrib x)).flatten ++ [false]))
  | [] => ⟨Budget.unit, fun x σ _ _ h0 => ⟨1, by
      rw [Budget.soft_unit]; exact_mod_cast G.positive x, by
      simpa [writeEntries, h0] using (Runs.push (σ := σ) (r := 0) (a := false))⟩⟩
  | e :: es => by
    obtain ⟨P, hP⟩ := writeEntries_runs hG hout es
    obtain ⟨Q, hQ⟩ := entry_runs hG hout e
    refine ⟨P.join Q, fun x σ hv hf h0 => ?_⟩
    obtain ⟨t, ht, ht'⟩ := hP x σ hv hf h0
    set tail := (es.map (contrib x)).flatten ++ [false]
    have hf' : Free G.base (update σ 0 tail) := by
      intro i hi
      rw [update_of_ne (by omega : i ≠ 0), hf i hi]
    obtain ⟨u, hu, hu'⟩ := hQ x _ (hout x σ tail hv) hf'
    rw [update_self, update_idem] at hu'
    refine ⟨_, ?_, (ht'.seq hu').congr ?_⟩
    · rw [Nat.cast_add]
      exact (add_le_add ht hu).trans (P.soft_add_le Q _)
    · simp [tail]

end Write


/-! ### Assembly: the enumerator and Proposition 9.1 on the machine -/

section Final
open Classical

/-- All coordinates agree. -/
noncomputable def eqInd (c c' : Fin m → Term (ctx s)) : Ind (ctx s) :=
  Ind.all ((List.finRange m).map fun i => Ind.leZero ((c i).program.sub (c' i).program).abs)

theorem eqInd_P (c c' : Fin m → Term (ctx s)) (b : RHS s) :
    (eqInd c c').P b ↔ ∀ i, (c i).val b = (c' i).val b := by
  rw [eqInd, Ind.all_P]
  simp [Ind.leZero, sub_eq_zero]

/-- Accept a candidate that passes the test and repeats no earlier accepted one. -/
noncomputable def accInd (M : Model s m) (w : RatWeights m) (gs : List (Move m))
    (p : List (Fin m → Term (ctx s))) (c : Fin m → Term (ctx s)) : Ind (ctx s) :=
  (okInd M w gs c).and (Ind.all (p.map fun c' => (okInd M w gs c').imp (eqInd c' c).not))

variable (M w) in
noncomputable def entries : List (Term (ctx s) × List (Term (ctx s))) :=
  (withPrev (cands M w (bound M))).map fun pc =>
    (⟨_, (accInd M w (Graver.graver M).toList pc.1 pc.2).tag⟩, List.ofFn pc.2)

variable (M w) in
/-- The enumerator of Proposition 9.1: one fixed command for the model and the weights. -/
noncomputable def enumerator : Cmd := writeEntries (entries M w)

theorem pointBits_eq : ∀ (n : ℕ) (y : Point n),
    (Code.point n).enc y = (List.ofFn fun i => Code.nat.enc (y i)).flatten
  | 0, _ => rfl
  | n + 1, y => by
    have := pointBits_eq n (fun i => y i.succ)
    simp only [Code.point] at this ⊢
    rw [Code.pointBits, this, List.ofFn_succ, List.flatten_cons]

theorem listBits_eq {β : Type} (E : Code β) : ∀ l : List β,
    (Code.list E).enc l = (l.map fun y => true :: E.enc y).flatten ++ [false]
  | [] => rfl
  | y :: l => by
    have := listBits_eq E l
    simp only [Code.list] at this ⊢
    rw [Code.listBits, this]
    simp

theorem flatten_filterMap {β γ : Type} (C : β → Prop) [DecidablePred C] (k : β → γ)
    (h : β → List Bool) (h' : γ → List Bool) (hh : ∀ x, C x → h x = h' (k x)) :
    ∀ xs : List β, (xs.map fun x => if C x then h x else []).flatten =
      ((xs.filterMap fun x => if C x then some (k x) else none).map h').flatten
  | [] => rfl
  | x :: xs => by
    have := flatten_filterMap C k h h' hh xs
    by_cases hc : C x <;> simp [hc, this, hh x]

/-- Tickets 12, 13, 16, EXT-17 and the machine layer close `AllModes` with no hypothesis. -/
theorem allModes (M : Model s m) (w : RatWeights m) : AllModes (bitMachine s m) M w := by
  have hout : ∀ (b : RHS s) σ wd, (ctx s).valid b σ → (ctx s).valid b (update σ 0 wd) := by
    intro b σ wd hv r
    rw [update_of_ne (by omega), hv r]
  obtain ⟨B, hB⟩ := writeEntries_runs (G := ctx s) (by simp [ctx]) hout (entries M w)
  refine ⟨enumerator M w, B, fun b => ?_⟩
  have hv : (ctx s).valid b (load b) := fun r => load_succ b r
  have hf : Free (ctx s).base (load b) := fun r hr => load_beyond b (by simp [ctx] at hr; omega)
  obtain ⟨t, ht, hr⟩ := hB b (load b) hv hf (load_zero b)
  set gs := (Graver.graver M).toList
  set cs := cands M w (bound M)
  let ok : (Fin m → Term (ctx s)) → Prop := fun c => (okInd M w gs c).P b
  let key : (Fin m → Term (ctx s)) → Point m := fun c => pt c b
  set l := outS ok key (fun _ => False) cs
  have hnonneg : ∀ c, ok c → ∀ i, 0 ≤ (c i).val b := fun c hc => ((okInd_P M w gs c b).mp hc).1
  have hacc : ∀ pc : List (Fin m → Term (ctx s)) × (Fin m → Term (ctx s)),
      (accInd M w gs pc.1 pc.2).P b ↔
        ok pc.2 ∧ ¬ False ∧ ∀ z ∈ pc.1, ok z → key z ≠ key pc.2 := by
    intro pc
    simp only [accInd, Ind.and, Ind.all_P, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Ind.imp, Ind.not, eqInd_P, not_false_eq_true, true_and]
    refine and_congr_right fun hc => forall₂_congr fun z _ => imp_congr_right fun hz => ?_
    refine not_congr ⟨fun h => funext fun i => by simp [key, pt, h i], fun h i => ?_⟩
    have := congrFun h i
    simp only [key, pt] at this
    have h1 := hnonneg _ hz i
    have h2 := hnonneg _ hc i
    omega
  have hbits : ((entries M w).map (contrib b)).flatten ++ [false] = (Code.point m).list.enc l := by
    rw [listBits_eq, entries, List.map_map]
    congr 1
    simp only [l, outS]
    have := flatten_filterMap (fun pc : List (Fin m → Term (ctx s)) × (Fin m → Term (ctx s)) =>
        ok pc.2 ∧ ¬ False ∧ ∀ z ∈ pc.1, ok z → key z ≠ key pc.2) (fun pc => key pc.2)
      (fun pc => true :: coordBits (ctx s) b (List.ofFn pc.2))
      (fun y => true :: (Code.point m).enc y) ?_ (withPrev cs)
    · refine Eq.trans ?_ (this.trans (by congr!))
      congr 1
      refine List.map_congr_left fun pc _ => ?_
      by_cases h : (accInd M w gs pc.1 pc.2).P b
      · have h2 : (accInd M w (Graver.graver M).toList pc.1 pc.2).P b := h
        rw [ite_eq_left_of_eq_true _ _ (eq_true ((hacc pc).mp h))]
        simp [contrib, h2]
      · have h2 : ¬ (accInd M w (Graver.graver M).toList pc.1 pc.2).P b := h
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((hacc pc).mpr h')))]
        simp [contrib, h2]
    · intro pc hc
      congr 1
      rw [pointBits_eq, coordBits, List.map_ofFn]
      congr 1
      refine List.ofFn_inj.mpr (funext fun i => ?_)
      simp only [Function.comp, key, pt]
      congr 1
      have := hnonneg _ hc.1 i
      omega
  obtain ⟨n, hn, hleaf⟩ := Cmd.Runs.leaf (E := (Code.point m).list) hr (by rw [update_self, hbits])
  obtain ⟨hnd, hmem⟩ := outS_spec ok key cs (fun _ => False)
  have hG : MoveSet M gs.toFinset := by rw [Finset.toList_toFinset]; exact moveSet_graver M
  refine ⟨⟨l, n, 0⟩, hleaf, ?_, hnd, fun y => ?_⟩
  · have h2 := M.two_le_inputLength b
    have : (ctx s).L b = inputLength b := max_eq_right (by omega)
    rw [← this]
    exact le_trans (by exact_mod_cast hn) ht
  · rw [hmem]
    constructor
    · rintro ⟨-, c, -, hc, rfl⟩
      obtain ⟨-, hfe, hce⟩ := (okInd_P M w gs c b).mp hc
      have hx : pt c b ∈ M.fiber b := (Model.mem_fiber M b).mpr hfe
      exact (certified_iff hG hx).mp hce
    · intro hy
      obtain ⟨c, hc, hcv⟩ := cands_cover b hy
      have hpt : pt c b = y := funext fun i => by simp [pt, hcv i]
      refine ⟨not_false, c, hc, (okInd_P M w gs c b).mpr ⟨fun i => by rw [hcv i]; positivity,
        ?_, ?_⟩, hpt⟩
      · rw [hpt]; exact (Model.mem_fiber M b).mp hy.1
      · rw [hpt]; exact (certified_iff hG hy.1).mpr hy

end Final

end EntropyFiber.Modes.Impl

namespace EntropyFiber.Modes

/-- Proposition 9.1 on the bit machine, with no hypothesis. -/
theorem allModes_bitMachine (M : Model s m) (w : RatWeights m) :
    AllModes (bitMachine s m) M w :=
  Impl.allModes M w

/-- Emptiness on the bit machine: the same enumerator returns the empty list exactly on an
empty fiber. -/
theorem allModes_empty (M : Model s m) (w : RatWeights m) :
    ∃ (p : Cmd) (B : Budget), ∀ b, ∃ t,
      ((bitMachine s m).enumerate p b).leaf [] = some t ∧
      (t.steps : ℝ) ≤ B.soft (inputLength b) ∧ t.output.Nodup ∧
      (∀ y, y ∈ t.output ↔ IsMode M w.toReal b y) ∧ (t.output = [] ↔ M.fiber b = ∅) := by
  obtain ⟨p, B, h⟩ := allModes_bitMachine M w
  refine ⟨p, B, fun b => ?_⟩
  obtain ⟨t, h1, h2, h3, h4⟩ := h b
  refine ⟨t, h1, h2, h3, h4, ?_⟩
  rw [fiber_eq_empty_iff w.toReal, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun y => not_congr (h4 y)

end EntropyFiber.Modes
