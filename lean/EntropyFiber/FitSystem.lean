module

public import EntropyFiber.Fit
public import EntropyFiber.Circuits
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polynomial system for the fit and nonsingularity (main.pdf, Sections 9.3–9.5)

For a fixed model `A` and face support `I`, we choose `rank` independent rows `D` of `A_I` and
an integer kernel basis `C` of `A_I` once per face, independently of the right-hand side `b`.
Together with positive rational weights `w`, this defines:

* The square polynomial system `F_b` of `|I|` equations (`D x = b_D` and binomial stationarity
  equations `w^{c⁻} x^{c⁺} - w^{c⁺} x^{c⁻} = 0`), with Jacobian `DF` and determinant `Δ = det DF`
  independent of `b`.
* `fit_solves` and `fit_of_pos_sol`: the fit is the unique positive real solution of `F_b`.
* `jac_det_ne_zero` / `fit_jac_isUnit` (Lemma 9.2): at every positive real solution (in particular
  the fit), `DF` has diagonal form on the binomial rows and is invertible.
* The augmented system `J = ⟨F_1, ..., F_{m₀}, t Δ - 1⟩` in `|I| + 1` variables, with uniform
  support `augSupport` independent of `b`.
* `fitLift_solves`, `aug_last_eq_inv`, `aug_pos_sol_unique`: lifting of the fit and uniqueness of
  `t` for every complex solution.
* `augJac_det`: the block Jacobian of the augmented system has determinant `Δ²`.
* `finite_of_jacobian_det_ne_zero` and `zeroSetC_finite`: every complex zero set with everywhere
  invertible Jacobian is finite, via Taylor expansion, Nakayama's lemma, and Noetherianity.
* `exists_univariate_mem_augIdeal` (Lemma 9.3): for every coordinate, the rational ideal `J`
  contains a monic (hence nonzero) univariate polynomial over `ℚ`, via Hilbert's Nullstellensatz
  and `ℚ`-linear retraction from `ℂ`.
-/

@[expose] public section

namespace EntropyFiber.FitSystem

open Matrix MvPolynomial Triangulation Circuits

noncomputable section

open Classical

/-! ## General algebraic lemmas: partial derivatives, nonsingular finiteness, descent -/

section AlgebraHelpers

theorem pderiv_rename_eq_zero_of_notMem_range {R : Type*} [CommSemiring R] {σ τ : Type*}
    {f : σ → τ} {y : τ} (hy : y ∉ Set.range f) (p : MvPolynomial σ R) :
    pderiv y (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add, pderiv_X]
    have hne : f i ≠ y := fun h => hy ⟨i, h⟩
    simp [hne]

theorem pderiv_prod_pow_mul_X {R : Type*} [CommRing R] {n : ℕ} (u : Fin n → ℕ) (i : Fin n) :
    pderiv i (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ u j) * X i =
      (u i : MvPolynomial (Fin n) R) * ∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ u j := by
  have hsplit : (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ u j) =
      X i ^ u i * ∏ j ∈ Finset.univ.erase i, (X j : MvPolynomial (Fin n) R) ^ u j :=
    (Finset.mul_prod_erase Finset.univ (fun j => (X j : MvPolynomial (Fin n) R) ^ u j)
      (Finset.mem_univ i)).symm
  have hrest : pderiv i (∏ j ∈ Finset.univ.erase i, (X j : MvPolynomial (Fin n) R) ^ u j) = 0 := by
    have : ∀ s : Finset (Fin n), i ∉ s →
        pderiv i (∏ j ∈ s, (X j : MvPolynomial (Fin n) R) ^ u j) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hi
        rw [Finset.prod_insert ha, pderiv_mul, pderiv_pow, pderiv_X]
        have hia : a ≠ i := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [hia, ih his]
    exact this _ (Finset.notMem_erase i _)
  rw [hsplit, pderiv_mul, hrest, mul_zero, add_zero, pderiv_pow, pderiv_X, Pi.single_eq_same,
    mul_one]
  cases h : u i with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    ring

theorem aeval_pderiv_prod_pow_mul {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (u : Fin n → ℕ) (a : Fin n → K) (i : Fin n) :
    aeval a (pderiv i (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℚ) ^ u j)) * a i =
      (u i : K) * ∏ j : Fin n, a j ^ u j := by
  have h := congrArg (aeval a) (pderiv_prod_pow_mul_X (R := ℚ) u i)
  simpa [map_mul, map_prod, map_pow, aeval_X] using h

theorem pderiv_linear {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (d : R) (i : Fin n) :
    pderiv i ((∑ j : Fin n, C (c j) * X j) - C d) = C (c i) := by
  rw [map_sub, pderiv_C, sub_zero, map_sum]
  calc ∑ j : Fin n, pderiv i (C (c j) * X j)
      = ∑ j : Fin n, C (c j) * Pi.single (M := fun _ => MvPolynomial (Fin n) R) i 1 j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X]
    _ = C (c i) := by
        simp [Pi.single_apply]

theorem eval_pderiv_map {K : Type*} [CommRing K] [Algebra ℚ K] {σ : Type*}
    (z : σ → K) (q : σ) (p : MvPolynomial σ ℚ) :
    eval z (pderiv q (map (algebraMap ℚ K) p)) = aeval z (pderiv q p) := by
  rw [pderiv_map, eval_map]
  rfl

/-- The kernel of evaluation at `z` is generated by the linear factors `X q - C (z q)`. -/
theorem ker_eval_eq_span {K : Type*} [CommRing K] {n : ℕ} (z : Fin n → K) :
    RingHom.ker (eval z) = Ideal.span (Set.range fun q : Fin n => X q - C (z q)) := by
  set I : Ideal (MvPolynomial (Fin n) K) := Ideal.span (Set.range fun q : Fin n => X q - C (z q))
  have hsub : ∀ p : MvPolynomial (Fin n) K, p - C (eval z p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have : p + q - C (eval z (p + q)) = (p - C (eval z p)) + (q - C (eval z q)) := by
        simp [map_add]; ring
      rw [this]
      exact I.add_mem hp hq
    | mul_X p q hp =>
      have : p * X q - C (eval z (p * X q)) =
          (p - C (eval z p)) * X q + C (eval z p) * (X q - C (z q)) := by
        simp [map_mul]; ring
      rw [this]
      exact I.add_mem (I.mul_mem_right _ hp)
        (I.mul_mem_left _ (Ideal.subset_span ⟨q, rfl⟩))
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker] at hp
    simpa [hp] using hsub p
  · intro hp
    rw [RingHom.mem_ker]
    refine Submodule.span_induction (fun _ hx => ?_) (by simp)
      (fun _ _ _ _ hx hy => by simp [map_add, hx, hy])
      (fun a _ _ hx => by simp [map_mul, hx]) hp
    rcases hx with ⟨q, rfl⟩
    simp

/-- First-order Taylor remainder lies in the square of the maximal ideal at `z`. -/
theorem taylor_mem_sq {K : Type*} [CommRing K] {n : ℕ} (z : Fin n → K)
    (f : MvPolynomial (Fin n) K) :
    f - C (eval z f) - ∑ q : Fin n, C (eval z (pderiv q f)) * (X q - C (z q)) ∈
      (RingHom.ker (eval z)) ^ 2 := by
  set M := RingHom.ker (eval z)
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh =>
    have heq : g + h - C (eval z (g + h)) -
        ∑ q : Fin n, C (eval z (pderiv q (g + h))) * (X q - C (z q)) =
        (g - C (eval z g) - ∑ q : Fin n, C (eval z (pderiv q g)) * (X q - C (z q))) +
        (h - C (eval z h) - ∑ q : Fin n, C (eval z (pderiv q h)) * (X q - C (z q))) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [heq]
    exact (M ^ 2).add_mem hg hh
  | mul_X g r hg =>
    have hsum : ∑ q : Fin n, C (eval z (pderiv q (g * X r))) * (X q - C (z q)) =
        C (z r) * (∑ q : Fin n, C (eval z (pderiv q g)) * (X q - C (z q))) +
          C (eval z g) * (X r - C (z r)) := by
      have hterm : ∀ q : Fin n,
          C (eval z (pderiv q (g * X r))) * (X q - C (z q)) =
            C (z r) * (C (eval z (pderiv q g)) * (X q - C (z q))) +
              if r = q then C (eval z g) * (X q - C (z q)) else 0 := by
        intro q
        rw [pderiv_mul, pderiv_X]
        by_cases h : r = q
        · subst h
          simp only [Pi.single_eq_same, mul_one, map_add, map_mul, eval_X, ite_true]
          ring
        · have hne : q ≠ r := Ne.symm h
          simp only [Pi.single_apply, h, ite_false, mul_zero, add_zero, map_mul, eval_X]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have heq : g * X r - C (eval z (g * X r)) -
        ∑ q : Fin n, C (eval z (pderiv q (g * X r))) * (X q - C (z q)) =
        C (z r) * (g - C (eval z g) - ∑ q : Fin n, C (eval z (pderiv q g)) * (X q - C (z q))) +
          (g - C (eval z g)) * (X r - C (z r)) := by
      rw [hsum]
      simp only [map_mul, eval_X]
      ring
    rw [heq]
    refine (M ^ 2).add_mem ((M ^ 2).mul_mem_left _ hg) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (by simp [M]) (by simp [M])

/-- Any square polynomial system over a field whose Jacobian has nonzero determinant at every
solution has a finite solution set. -/
theorem finite_of_jacobian_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (G : Fin n → MvPolynomial (Fin n) K)
    (hdet : ∀ z : Fin n → K, (∀ p, eval z (G p) = 0) →
      (Matrix.of fun p q => eval z (pderiv q (G p))).det ≠ 0) :
    {z : Fin n → K | ∀ p, eval z (G p) = 0}.Finite := by
  let S := MvPolynomial (Fin n) K
  set I : Ideal S := Ideal.span (Set.range G)
  set R := S ⧸ I
  let π : S →+* R := Ideal.Quotient.mk I
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R π Ideal.Quotient.mk_surjective
  let V : Set (Fin n → K) := {z | ∀ p, eval z (G p) = 0}
  -- Quotient evaluation and maximal ideal for each solution z ∈ V
  let ev (z : V) : R →+* K := Ideal.Quotient.lift I (eval z.1) fun a ha => by
    refine Submodule.span_induction (fun _ hx => ?_) (by simp)
      (fun _ _ _ _ hx hy => by simp [map_add, hx, hy])
      (fun c _ _ hx => by simp [map_mul, hx]) ha
    rcases hx with ⟨p, rfl⟩
    exact z.2 p
  have hev (z : V) (f : S) : ev z (π f) = eval z.1 f := rfl
  let M (z : V) : Ideal R := RingHom.ker (ev z)
  have hM_span (z : V) : M z = Ideal.span (Set.range fun q : Fin n => π (X q - C (z.1 q))) := by
    ext y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · intro hy
      have hf : f ∈ RingHom.ker (eval z.1) := by
        rw [RingHom.mem_ker]
        exact (hev z f).symm.trans (RingHom.mem_ker.mp hy)
      rw [ker_eval_eq_span] at hf
      refine Submodule.span_induction (fun _ hx => ?_) (by simp)
        (fun _ _ _ _ hx hy => by rw [map_add]; exact (Ideal.span _).add_mem hx hy)
        (fun c x _ hx => by
          change π (c * x) ∈ _
          rw [map_mul]
          exact (Ideal.span _).mul_mem_left _ hx) hf
      rcases hx with ⟨q, rfl⟩
      exact Ideal.subset_span ⟨q, rfl⟩
    · intro hy
      refine Submodule.span_induction (fun _ hx => ?_) (by simp)
        (fun _ _ _ _ hx hy => (M z).add_mem hx hy)
        (fun c _ _ hx => (M z).mul_mem_left c hx) hy
      rcases hx with ⟨q, rfl⟩
      simp [M, hev]
  -- At every z ∈ V, invertibility of the Jacobian yields M z ≤ M z • M z
  have hM_idem : ∀ z : V, M z ≤ M z • M z := by
    intro z
    rw [Ideal.smul_eq_mul]
    have hsq : M z ^ 2 = M z * M z := pow_two (M z)
    rw [← hsq]
    have hmap_sq : ∀ f ∈ (RingHom.ker (eval z.1)) ^ 2, π f ∈ M z ^ 2 := by
      intro f hf
      have hle : ((RingHom.ker (eval z.1)) ^ 2).map π ≤ M z ^ 2 := by
        have h1 : (RingHom.ker (eval z.1)).map π ≤ M z := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha
          simpa [M, hev] using ha
        rw [Ideal.map_pow, pow_two, pow_two]
        exact Ideal.mul_mono h1 h1
      exact hle (Ideal.mem_map_of_mem π hf)
    let J : Matrix (Fin n) (Fin n) K := Matrix.of fun p q => eval z.1 (pderiv q (G p))
    have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (hdet z.1 z.2)
    have hinv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ
    have hrow : ∀ p : Fin n,
        ∑ q : Fin n, π (C (J p q)) * π (X q - C (z.1 q)) ∈ M z ^ 2 := by
      intro p
      have ht := hmap_sq _ (taylor_mem_sq z.1 (G p))
      have hG0 : π (G p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p, rfl⟩)
      have hGp : eval z.1 (G p) = 0 := z.2 p
      have : π (G p - C (eval z.1 (G p)) -
          ∑ q : Fin n, C (eval z.1 (pderiv q (G p))) * (X q - C (z.1 q))) =
          -(∑ q : Fin n, π (C (J p q)) * π (X q - C (z.1 q))) := by
        simp [map_sub, map_sum, map_mul, hG0, hGp, J]
      rw [this] at ht
      simpa using (M z ^ 2).neg_mem ht
    have hgen : Ideal.span (Set.range fun q : Fin n => π (X q - C (z.1 q))) ≤ M z ^ 2 := by
      rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      have hcomb : ∑ p : Fin n, π (C (J⁻¹ r p)) *
          (∑ q : Fin n, π (C (J p q)) * π (X q - C (z.1 q))) ∈ M z ^ 2 :=
        (M z ^ 2).sum_mem fun p _ => (M z ^ 2).mul_mem_left _ (hrow p)
      have hsimpl : ∑ p : Fin n, π (C (J⁻¹ r p)) *
          (∑ q : Fin n, π (C (J p q)) * π (X q - C (z.1 q))) = π (X r - C (z.1 r)) := by
        calc ∑ p : Fin n, π (C (J⁻¹ r p)) * (∑ q : Fin n, π (C (J p q)) * π (X q - C (z.1 q)))
            = ∑ p : Fin n, ∑ q : Fin n,
                (π (C (J⁻¹ r p)) * π (C (J p q))) * π (X q - C (z.1 q)) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ q : Fin n, (∑ p : Fin n, π (C (J⁻¹ r p)) * π (C (J p q))) * π (X q - C (z.1 q)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
          _ = ∑ q : Fin n, π (C ((J⁻¹ * J) r q)) * π (X q - C (z.1 q)) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              congr 1
              simp only [Matrix.mul_apply, map_sum, map_mul]
          _ = π (X r - C (z.1 r)) := by
              rw [hinv]
              simp [Matrix.one_apply]
      rwa [hsimpl] at hcomb
    rw [← hM_span z] at hgen
    exact hgen
  -- By Nakayama's lemma, each z ∈ V has a separator r z ∈ R vanishing at all other points of V
  have hsep : ∀ z : V, ∃ r : R, r - 1 ∈ M z ∧ ∀ x ∈ M z, r * x = 0 := fun z =>
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (M z) (M z)
      (IsNoetherian.noetherian (M z)) (hM_idem z)
  choose r hr1 hr0 using hsep
  have hr_self : ∀ z : V, r z ∉ M z := by
    intro z hmem
    have h1 : (1 : R) ∈ M z := by
      have := (M z).sub_mem hmem (hr1 z)
      simpa using this
    have : ev z 1 = 0 := h1
    simp at this
  have hr_other : ∀ z z' : V, z ≠ z' → r z ∈ M z' := by
    intro z z' hne
    have hne' : z.1 ≠ z'.1 := fun h => hne (Subtype.ext h)
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hne'
    have hxq : π (X q - C (z.1 q)) ∈ M z := by simp [M, hev]
    have hmul : r z * π (X q - C (z.1 q)) = 0 := hr0 z _ hxq
    have heval := congrArg (ev z') hmul
    simp only [map_mul, map_zero, hev, map_sub, eval_X, eval_C] at heval
    have hdiff : z'.1 q - z.1 q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    exact (mul_eq_zero.mp heval).resolve_right hdiff
  -- The ideal generated by {r z | z ∈ V} is finitely generated in the Noetherian ring R
  set L : Ideal R := Ideal.span (Set.range r)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian L
  have hT_mem : ∀ t : T, ∃ c : V →₀ R, (c.sum fun z a => a * r z) = t.1 := by
    intro t
    have ht : t.1 ∈ L := by rw [← hT]; exact Ideal.subset_span t.2
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ht
    exact ⟨c, by simpa [smul_eq_mul] using hc⟩
  choose c hc using hT_mem
  let F : Finset V := T.attach.biUnion fun t => (c t).support
  have hcover : ∀ z₀ : V, z₀ ∈ F := by
    intro z₀
    by_contra hnot
    have hle : L ≤ M z₀ := by
      rw [← hT, Ideal.span_le]
      intro t ht
      have hsum : t = (c ⟨t, ht⟩).sum fun z a => a * r z := (hc ⟨t, ht⟩).symm
      rw [hsum, Finsupp.sum]
      refine (M z₀).sum_mem fun z hz => (M z₀).mul_mem_left _ (hr_other z z₀ ?_)
      rintro rfl
      exact hnot (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, hz⟩)
    exact hr_self z₀ (hle (Ideal.subset_span ⟨z₀, rfl⟩))
  exact (F.finite_toSet.image Subtype.val).subset fun z hz =>
    ⟨⟨z, hz⟩, hcover ⟨z, hz⟩, rfl⟩

/-! ### `ℚ`-linear retraction from `ℂ` to `ℚ` for Nullstellensatz descent -/

/-- Apply a `ℚ`-linear map `π : ℂ →ₗ[ℚ] ℚ` coefficientwise to a multivariate polynomial. -/
def retractMv {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℚ :=
  ∑ m ∈ p.support, monomial m (π (p.coeff m))

/-- Apply a `ℚ`-linear map `π : ℂ →ₗ[ℚ] ℚ` coefficientwise to a univariate polynomial. -/
def retractPoly (π : ℂ →ₗ[ℚ] ℚ) (f : Polynomial ℂ) : Polynomial ℚ :=
  ∑ d ∈ f.support, Polynomial.monomial d (π (f.coeff d))

theorem coeff_retractMv {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ) (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (retractMv π p).coeff m = π (p.coeff m) := by
  unfold retractMv
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

theorem coeff_retractPoly (π : ℂ →ₗ[ℚ] ℚ) (f : Polynomial ℂ) (d : ℕ) :
    (retractPoly π f).coeff d = π (f.coeff d) := by
  unfold retractPoly
  have hsum : (∑ n ∈ f.support, Polynomial.monomial n (π (f.coeff n))).coeff d =
      ∑ n ∈ f.support, (Polynomial.monomial n (π (f.coeff n))).coeff d :=
    map_sum (Polynomial.lcoeff ℚ d) _ _
  rw [hsum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem retractMv_zero {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ) : retractMv π (0 : MvPolynomial σ ℂ) = 0 := by
  ext m; simp [coeff_retractMv]

theorem retractMv_add {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ) (p q : MvPolynomial σ ℂ) :
    retractMv π (p + q) = retractMv π p + retractMv π q := by
  ext m; simp [coeff_retractMv, map_add]

theorem retractMv_sum {σ ι : Type*} (π : ℂ →ₗ[ℚ] ℚ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℂ) :
    retractMv π (∑ i ∈ s, f i) = ∑ i ∈ s, retractMv π (f i) := by
  ext m; simp [coeff_retractMv, map_sum]

theorem retractMv_mul_map {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ)
    (q : MvPolynomial σ ℂ) (g : MvPolynomial σ ℚ) :
    retractMv π (q * map (algebraMap ℚ ℂ) g) = retractMv π q * g := by
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, retractMv_add, h₁, h₂, retractMv_add, add_mul]
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, mul_add, retractMv_add, h₁, h₂, mul_add]
    | monomial b d =>
      ext m
      have hmon : retractMv π (monomial a c) = monomial a (π c) := by
        ext k
        simp only [coeff_retractMv, coeff_monomial]
        split_ifs <;> simp
      rw [map_monomial, monomial_mul_monomial, coeff_retractMv, coeff_monomial, hmon,
        monomial_mul_monomial, coeff_monomial]
      split_ifs
      · change π (c * (d : ℂ)) = π c * d
        rw [mul_comm c (d : ℂ), show (d : ℂ) * c = d • c from (Algebra.smul_def d c).symm,
          map_smul, smul_eq_mul, mul_comm]
      · simp

theorem retractMv_aeval_X {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ) (i : σ) (f : Polynomial ℂ) :
    retractMv π (Polynomial.aeval (X i) f) = Polynomial.aeval (X i) (retractPoly π f) := by
  have expandC : Polynomial.aeval (X i : MvPolynomial σ ℂ) f =
      ∑ d ∈ f.support, monomial (Finsupp.single i d) (f.coeff d) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [MvPolynomial.C_mul_X_pow_eq_monomial]
  have expandQ : Polynomial.aeval (X i : MvPolynomial σ ℚ) (retractPoly π f) =
      ∑ d ∈ (retractPoly π f).support, monomial (Finsupp.single i d) ((retractPoly π f).coeff d) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [expandC, expandQ]
  ext m
  rw [coeff_retractMv, coeff_sum, coeff_sum, map_sum]
  simp only [coeff_monomial, coeff_retractPoly]
  have hsub : (retractPoly π f).support ⊆ f.support := by
    intro d hd
    rw [Polynomial.mem_support_iff, coeff_retractPoly] at hd
    rw [Polynomial.mem_support_iff]
    intro h0
    exact hd (by simp [h0])
  rw [← Finset.sum_subset hsub fun d _ hd => ?_]
  · refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  · rw [Polynomial.notMem_support_iff, coeff_retractPoly] at hd
    split_ifs <;> simp [hd]

theorem retractPoly_monic {π : ℂ →ₗ[ℚ] ℚ} (h1 : π 1 = 1) {f : Polynomial ℂ} (hf : f.Monic) :
    (retractPoly π f).Monic := by
  have hle : (retractPoly π f).natDegree ≤ f.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    rw [coeff_retractPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hd, map_zero]
  have htop : (retractPoly π f).coeff f.natDegree = 1 := by
    rw [coeff_retractPoly, hf.coeff_natDegree, h1]
  have hge : f.natDegree ≤ (retractPoly π f).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero)
  have hdeg : (retractPoly π f).natDegree = f.natDegree := le_antisymm hle hge
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]

theorem retractMv_mem_ideal {σ : Type*} (π : ℂ →ₗ[ℚ] ℚ) {S : Set (MvPolynomial σ ℚ)}
    {h : MvPolynomial σ ℂ} (hh : h ∈ Ideal.span (map (algebraMap ℚ ℂ) '' S)) :
    retractMv π h ∈ Ideal.span S := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).mp hh
  rw [Finsupp.linearCombination_apply, Finsupp.sum, retractMv_sum]
  refine (Ideal.span S).sum_mem fun p _ => ?_
  obtain ⟨g, hg, hpg⟩ := p.2
  simp only [smul_eq_mul, ← hpg, retractMv_mul_map]
  exact (Ideal.span S).mul_mem_left _ (Ideal.subset_span hg)

theorem aeval_poly_aeval_X {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {σ : Type*}
    (z : σ → K) (i : σ) (p : Polynomial R) :
    aeval z (Polynomial.aeval (X i : MvPolynomial σ R) p) = Polynomial.aeval (z i) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d a => simp [Polynomial.aeval_monomial, map_mul, map_pow, aeval_X]

/-- If the complex zero set of a rational polynomial list is finite, then the rational ideal
contains a monic (hence nonzero) univariate polynomial in every coordinate. -/
theorem exists_univariate_of_finite_zeroSetC {n : ℕ} (gens : List (MvPolynomial (Fin n) ℚ))
    (hfin : {z : Fin n → ℂ | ∀ g ∈ gens, aeval z g = 0}.Finite) (i : Fin n) :
    ∃ f : Polynomial ℚ, f.Monic ∧
      Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ gens} := by
  set S : Set (MvPolynomial (Fin n) ℚ) := {x | x ∈ gens}
  set J : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (map (algebraMap ℚ ℂ) '' S)
  have hloc : MvPolynomial.zeroLocus ℂ J = {z : Fin n → ℂ | ∀ g ∈ gens, aeval z g = 0} := by
    rw [MvPolynomial.zeroLocus_span]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
    · simpa [aeval_def, eval₂_map] using h g hg
    · simpa [aeval_def, eval₂_map] using h g hg
  let F : Finset (Fin n → ℂ) := hfin.toFinset
  let P : Polynomial ℂ := ∏ z ∈ F, (Polynomial.X - Polynomial.C (z i))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic F _ fun _ _ => Polynomial.monic_X_sub_C _
  have hvan : Polynomial.aeval (X i) P ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hzF : z ∈ F := hfin.mem_toFinset.mpr (hloc ▸ hz)
    have hev : aeval z (Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ) P) = Polynomial.eval (z i) P := by
      rw [aeval_poly_aeval_X]
      rfl
    rw [hev, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hzF (by simp)
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, Ideal.mem_radical_iff] at hvan
  obtain ⟨k, hk⟩ := hvan
  rw [← map_pow] at hk
  have hinj : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ) hinj
  have hπ1 : π 1 = 1 := by
    have := LinearMap.congr_fun hπ 1
    simpa using this
  refine ⟨retractPoly π (P ^ k), retractPoly_monic hπ1 (hP_monic.pow k), ?_⟩
  rw [← retractMv_aeval_X]
  exact retractMv_mem_ideal π hk

end AlgebraHelpers

/-! ## Face-independent row selection and integer kernel basis (Section 9.3) -/

section Setup

variable {s m : ℕ}

/-- The columns of `A` on the support `I`, indexed by `Fin I.card`. -/
def colsMat (A : Model s m) (I : Finset (Fin m)) : Matrix (Fin s) (Fin I.card) ℤ :=
  A.A.submatrix id (listed I)

/-- The real rank of the active column submatrix `A_I`. -/
def rank (A : Model s m) (I : Finset (Fin m)) : ℕ :=
  (realMat (colsMat A I)).rank

/-- The kernel dimension `|I| - rank(A_I)`, matching `Face.dim`. -/
def dim (A : Model s m) (I : Finset (Fin m)) : ℕ :=
  I.card - rank A I

theorem rank_le_card (A : Model s m) (I : Finset (Fin m)) : rank A I ≤ I.card := by
  have h := (realMat (colsMat A I)).mulVecLin.finrank_range_add_finrank_ker
  change rank A I + _ = _ at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem rank_add_dim (A : Model s m) (I : Finset (Fin m)) : rank A I + dim A I = I.card := by
  have := rank_le_card A I
  unfold dim
  omega

theorem dim_eq_face_dim {A : Model s m} {b : RHS s} (F : Face A b) : dim A F.I = F.dim := by
  unfold dim rank Face.dim
  congr 1
  let e : Fin F.I.card ≃ ↥F.I := F.I.equivFin.symm
  let M₁ : Matrix (Fin s) (Fin F.I.card) ℝ := realMat (colsMat A F.I)
  let M₂ : Matrix (Fin s) (↥F.I) ℝ := Matrix.of fun i j => (A.A i j.val : ℝ)
  change M₁.rank = M₂.rank
  unfold Matrix.rank
  have hrange : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ e.symm, ?_⟩
      funext i
      simp only [M₁, M₂, realMat, colsMat, listed, mulVec, dotProduct, map_apply, submatrix_apply,
        id, of_apply, Function.comp_apply, Equiv.symm_symm, e]
      refine (Equiv.sum_comp F.I.equivFin.symm
        (fun j : ↥F.I => (A.A i j.val : ℝ) * x (F.I.equivFin j))).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ e, ?_⟩
      funext i
      simp only [M₁, M₂, realMat, colsMat, listed, mulVec, dotProduct, map_apply, submatrix_apply,
        id, of_apply, Function.comp_apply, e]
      exact Equiv.sum_comp F.I.equivFin.symm fun j : ↥F.I => (A.A i j.val : ℝ) * x j
  rw [hrange]

/-- Equivalence splitting `Fin |I|` into `rank` linear equations and `dim` binomial equations. -/
def splitEquiv (A : Model s m) (I : Finset (Fin m)) : Fin (rank A I) ⊕ Fin (dim A I) ≃ Fin I.card :=
  finSumFinEquiv.trans (finCongr (rank_add_dim A I))

/-- Face-independent linear rows `D` and integer kernel basis `C` for support `I`. -/
structure Basis (A : Model s m) (I : Finset (Fin m)) where
  rows : Fin (rank A I) → Fin s
  ker_D_eq : ∀ v : Fin I.card → ℝ,
    realMat ((colsMat A I).submatrix rows id) *ᵥ v = 0 ↔ realMat (colsMat A I) *ᵥ v = 0
  C : Matrix (Fin I.card) (Fin (dim A I)) ℤ
  integral : LinearMap.range C.mulVecLin = LinearMap.ker (colsMat A I).mulVecLin
  unique : Function.Injective C.mulVec
  realRange : LinearMap.range (realMat C).mulVecLin = LinearMap.ker (realMat (colsMat A I)).mulVecLin
  realUnique : Function.Injective (realMat C).mulVec

/-- Independent rows of `A_I` and an integer kernel basis exist for every support `I`. -/
theorem basis_exists (A : Model s m) (I : Finset (Fin m)) : Nonempty (Basis A I) := by
  set R : Matrix (Fin s) (Fin I.card) ℝ := realMat (colsMat A I)
  have hrow_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range R)) = rank A I := by
    have hrange : LinearMap.range Rᵀ.mulVecLin = Submodule.span ℝ (Set.range R) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        have : Rᵀ.mulVecLin x = ∑ i : Fin s, x i • R i := by
          funext j
          simp only [mulVecLin_apply, mulVec, dotProduct, transpose_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro hv
        refine Submodule.span_induction (fun _ hx => ?_) ⟨0, by simp⟩
          (fun _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]⟩)
          (fun a _ _ ⟨x, hx⟩ => ⟨a • x, by rw [map_smul, hx]⟩) hv
        rcases hx with ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        funext j
        simp
    change Module.finrank ℝ (Submodule.span ℝ (Set.range R)) = R.rank
    rw [← Matrix.rank_transpose R, Matrix.rank, hrange]
  obtain ⟨Bset, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℝ (Set.range R)
  have hBfin : Bset.Finite := (Set.finite_range R).subset hBsub
  let : Fintype Bset := hBfin.fintype
  have hBcard : Fintype.card Bset = rank A I := by
    let b := Module.Basis.span hBind
    have h1 : Module.finrank ℝ (Submodule.span ℝ Bset) = Fintype.card Bset := by
      have h0 := Module.finrank_eq_card_basis b
      rw [Subtype.range_coe] at h0
      exact h0
    rw [hBspan, hrow_rank] at h1
    exact h1.symm
  have hchoose : ∀ u : Bset, ∃ i : Fin s, R i = u.1 := fun u => hBsub u.2
  choose pick hpick using hchoose
  let e : Fin (rank A I) ≃ Bset := (Fintype.equivFinOfCardEq hBcard).symm
  let rows : Fin (rank A I) → Fin s := fun k => pick (e k)
  have hrows_span : Submodule.span ℝ (Set.range fun k => R (rows k)) =
      Submodule.span ℝ (Set.range R) := by
    rw [← hBspan]
    congr 1
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      simp [rows, hpick]
    · intro hu
      refine ⟨e.symm ⟨u, hu⟩, ?_⟩
      simp [rows, hpick]
  have hker : ∀ v : Fin I.card → ℝ,
      realMat ((colsMat A I).submatrix rows id) *ᵥ v = 0 ↔ R *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv
      funext i
      have hmem : R i ∈ Submodule.span ℝ (Set.range fun k => R (rows k)) := by
        rw [hrows_span]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hdot : ∀ w ∈ Submodule.span ℝ (Set.range fun k => R (rows k)), dotProduct w v = 0 := by
        intro w hw
        refine Submodule.span_induction (fun _ hx => ?_) (by simp)
          (fun _ _ _ _ hx hy => by rw [add_dotProduct, hx, hy, add_zero])
          (fun a _ _ hx => by rw [smul_dotProduct, hx, smul_zero]) hw
        rcases hx with ⟨k, rfl⟩
        exact congrFun hv k
      exact hdot (R i) hmem
    · intro hv
      funext k
      exact congrFun hv (rows k)
  obtain ⟨L⟩ := lattice_exists (colsMat A I)
  exact ⟨⟨rows, hker, L.B, L.integral, L.unique, L.realRange, L.realUnique⟩⟩

/-- Canonical choice of face-independent linear rows and integer kernel basis for `(A, I)`. -/
def basis (A : Model s m) (I : Finset (Fin m)) : Basis A I := (basis_exists A I).some

end Setup

/-! ## The polynomial system, Jacobian, and augmented system (Sections 9.3–9.5) -/

namespace Basis

variable {s m : ℕ} {A : Model s m} {I : Finset (Fin m)} (B : Basis A I)

/-- The retained independent rows of `A_I`. -/
def D : Matrix (Fin (rank A I)) (Fin I.card) ℤ := (colsMat A I).submatrix B.rows id

/-- The `l`-th integer kernel basis vector, extended by zero outside `I`. -/
def colMove (l : Fin (dim A I)) : Move m :=
  Function.extend (listed I) (fun j => B.C j l) 0

theorem colMove_listed (l : Fin (dim A I)) (j : Fin I.card) :
    B.colMove l (listed I j) = B.C j l :=
  (listed_inj I).extend_apply _ _ j

theorem colMove_off (l : Fin (dim A I)) {i : Fin m} (hi : i ∉ I) : B.colMove l i = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ (I.equivFin.symm j).property)

theorem colMove_kernel {b : RHS s} {F : Face A b} (hI : F.I = I) (l : Fin (dim A I)) :
    F.kernel (B.colMove l) := by
  refine ⟨?_, fun i hi => B.colMove_off l (hI ▸ hi)⟩
  have h1 : colsMat A I *ᵥ (fun j => B.C j l) = 0 := by
    have hmem : B.C *ᵥ Pi.single l 1 ∈ LinearMap.ker (colsMat A I).mulVecLin := by
      rw [← B.integral]
      exact ⟨Pi.single l 1, rfl⟩
    have hcol : B.C *ᵥ Pi.single l 1 = fun j => B.C j l := by
      funext j; simp [mulVec, dotProduct, Pi.single_apply]
    rwa [LinearMap.mem_ker, mulVecLin_apply, hcol] at hmem
  have h2 : B.colMove l ∘ listed I = fun j => B.C j l := funext (B.colMove_listed l)
  rw [← listed_mulVec A.A I (fun i hi => B.colMove_off l hi), h2]
  exact h1

theorem colMove_mem_circuits_kernel {b : RHS s} {F : Face A b} (hI : F.I = I) (l : Fin (dim A I)) :
    Circuits.real (B.colMove l) ∈ Circuits.kernel F :=
  Circuits.real_mem.mpr (B.colMove_kernel hI l)

/-- Nonnegative positive part of an integer vector. -/
def posPart (c : Fin I.card → ℤ) : Fin I.card → ℕ := fun j => (c j).toNat

/-- Nonnegative negative part of an integer vector. -/
def negPart (c : Fin I.card → ℤ) : Fin I.card → ℕ := fun j => (-c j).toNat

theorem posPart_sub_negPart (c : Fin I.card → ℤ) (j : Fin I.card) :
    (posPart c j : ℤ) - (negPart c j : ℤ) = c j := by
  unfold posPart negPart
  omega

/-- Active rational weights indexed by `Fin I.card`. -/
def wI (w : RatWeights m) (j : Fin I.card) : ℚ := w.val (listed I j)

theorem wI_pos (w : RatWeights m) (j : Fin I.card) : 0 < wI (I := I) w j :=
  w.property (listed I j)

/-- Weight monomial `w^u` over `ℚ`. -/
def wPow (w : RatWeights m) (u : Fin I.card → ℕ) : ℚ := ∏ j : Fin I.card, wI (I := I) w j ^ u j

theorem wPow_pos (w : RatWeights m) (u : Fin I.card → ℕ) : 0 < wPow (I := I) w u :=
  Finset.prod_pos fun j _ => pow_pos (wI_pos (I := I) w j) _

/-- Variable monomial `x^u` over `ℚ`. -/
def xMonom (u : Fin I.card → ℕ) : MvPolynomial (Fin I.card) ℚ :=
  ∏ j : Fin I.card, (X j : MvPolynomial (Fin I.card) ℚ) ^ u j

/-- The `k`-th linear equation `∑_j D_{k,j} x_j - b_{rows k}`. -/
def linEq (b : RHS s) (k : Fin (rank A I)) : MvPolynomial (Fin I.card) ℚ :=
  (∑ j : Fin I.card, MvPolynomial.C (B.D k j : ℚ) * X j) - MvPolynomial.C (b (B.rows k) : ℚ)

/-- The `l`-th binomial stationarity equation `w^{c⁻} x^{c⁺} - w^{c⁺} x^{c⁻}`. -/
def binEq (w : RatWeights m) (l : Fin (dim A I)) : MvPolynomial (Fin I.card) ℚ :=
  let c : Fin I.card → ℤ := fun j => B.C j l
  MvPolynomial.C (wPow (I := I) w (negPart c)) * xMonom (posPart c) -
    MvPolynomial.C (wPow (I := I) w (posPart c)) * xMonom (negPart c)

/-- The square polynomial system `F_b` of `|I|` equations in `|I|` variables over `ℚ`. -/
def eqs (w : RatWeights m) (b : RHS s) (p : Fin I.card) : MvPolynomial (Fin I.card) ℚ :=
  match (splitEquiv A I).symm p with
  | .inl k => B.linEq b k
  | .inr l => B.binEq w l

@[simp] theorem eqs_inl (w : RatWeights m) (b : RHS s) (k : Fin (rank A I)) :
    B.eqs w b (splitEquiv A I (.inl k)) = B.linEq b k := by
  simp [eqs]

@[simp] theorem eqs_inr (w : RatWeights m) (b : RHS s) (l : Fin (dim A I)) :
    B.eqs w b (splitEquiv A I (.inr l)) = B.binEq w l := by
  simp [eqs]

/-- The Jacobian matrix `DF(x)` over `ℚ[x]`, independent of `b`. -/
def jac (w : RatWeights m) : Matrix (Fin I.card) (Fin I.card) (MvPolynomial (Fin I.card) ℚ) :=
  Matrix.of fun p q => pderiv q (B.eqs w 0 p)

theorem pderiv_eqs (w : RatWeights m) (b : RHS s) (p q : Fin I.card) :
    pderiv q (B.eqs w b p) = B.jac w p q := by
  simp only [jac, of_apply, eqs]
  cases h : (splitEquiv A I).symm p with
  | inl k => simp [linEq]
  | inr l => rfl

theorem jac_inl (w : RatWeights m) (k : Fin (rank A I)) (q : Fin I.card) :
    B.jac w (splitEquiv A I (.inl k)) q = MvPolynomial.C (B.D k q : ℚ) := by
  rw [jac, of_apply, eqs_inl, linEq, pderiv_linear]

theorem jac_inr (w : RatWeights m) (l : Fin (dim A I)) (q : Fin I.card) :
    B.jac w (splitEquiv A I (.inr l)) q = pderiv q (B.binEq w l) := by
  simp [jac]

/-- The Jacobian determinant `Δ(x) = det DF(x)` over `ℚ[x]`, independent of `b`. -/
def delta (w : RatWeights m) : MvPolynomial (Fin I.card) ℚ := (B.jac w).det

/-- The augmented system `F_1, ..., F_{m₀}, t Δ - 1` in `|I| + 1` variables over `ℚ`. -/
def aug (w : RatWeights m) (b : RHS s) : Fin (I.card + 1) → MvPolynomial (Fin (I.card + 1)) ℚ :=
  Fin.snoc (fun p => rename Fin.castSucc (B.eqs w b p))
    (X (Fin.last I.card) * rename Fin.castSucc (B.delta w) - 1)

@[simp] theorem aug_castSucc (w : RatWeights m) (b : RHS s) (p : Fin I.card) :
    B.aug w b p.castSucc = rename Fin.castSucc (B.eqs w b p) :=
  Fin.snoc_castSucc _ _ p

@[simp] theorem aug_last (w : RatWeights m) (b : RHS s) :
    B.aug w b (Fin.last I.card) = X (Fin.last I.card) * rename Fin.castSucc (B.delta w) - 1 :=
  Fin.snoc_last _ _

/-- List of generators of the augmented system (matches `Eliminate.eliminantAt`). -/
def augList (w : RatWeights m) (b : RHS s) : List (MvPolynomial (Fin (I.card + 1)) ℚ) :=
  List.ofFn (B.aug w b)

theorem augList_length (w : RatWeights m) (b : RHS s) : (B.augList w b).length = I.card + 1 := by
  simp [augList]

theorem mem_augList {w : RatWeights m} {b : RHS s} {g : MvPolynomial (Fin (I.card + 1)) ℚ} :
    g ∈ B.augList w b ↔ ∃ p : Fin (I.card + 1), B.aug w b p = g := by
  simp only [augList, List.mem_ofFn]

/-- The ideal `J = ⟨F_1, ..., F_{m₀}, t Δ - 1⟩` over `ℚ`. -/
def augIdeal (w : RatWeights m) (b : RHS s) : Ideal (MvPolynomial (Fin (I.card + 1)) ℚ) :=
  Ideal.span {p | p ∈ B.augList w b}

/-- The complex zero set `V_ℂ(J)`. -/
def zeroSetC (w : RatWeights m) (b : RHS s) : Set (Fin (I.card + 1) → ℂ) :=
  {z | ∀ p, aeval z (B.aug w b p) = 0}

theorem mem_zeroSetC_iff_list {w : RatWeights m} {b : RHS s} {z : Fin (I.card + 1) → ℂ} :
    z ∈ B.zeroSetC w b ↔ ∀ g ∈ B.augList w b, aeval z g = 0 := by
  simp only [zeroSetC, Set.mem_ofPred_eq, mem_augList]
  constructor
  · rintro h g ⟨p, rfl⟩; exact h p
  · intro h p; exact h _ ⟨p, rfl⟩

/-- Uniform finite set of possible monomials of `augList w b`, independent of `b`. -/
def augSupport (w : RatWeights m) : Finset (Fin (I.card + 1) →₀ ℕ) :=
  insert 0 ((Finset.univ.image fun j : Fin I.card => Finsupp.single j.castSucc 1) ∪
    ((Finset.univ.biUnion fun l : Fin (dim A I) => (rename Fin.castSucc (B.binEq w l)).support) ∪
      (X (Fin.last I.card) * rename Fin.castSucc (B.delta w) - 1).support))

theorem augList_support_subset (w : RatWeights m) (b : RHS s)
    {g : MvPolynomial (Fin (I.card + 1)) ℚ} (hg : g ∈ B.augList w b) :
    g.support ⊆ B.augSupport w := by
  obtain ⟨p, rfl⟩ := B.mem_augList.mp hg
  refine Fin.lastCases ?_ (fun i => ?_) p
  · rw [aug_last]
    intro e he
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _ he))
  · rw [aug_castSucc, eqs]
    cases h : (splitEquiv A I).symm i with
    | inl k =>
      intro e he
      rw [MvPolynomial.mem_support_iff] at he
      by_cases he0 : e = 0
      · subst he0; exact Finset.mem_insert_self _ _
      · by_cases he1 : ∃ j : Fin I.card, e = Finsupp.single j.castSucc 1
        · obtain ⟨j, rfl⟩ := he1
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
        · exfalso
          apply he
          dsimp only [linEq]
          rw [map_sub, map_sum, rename_C]
          have hsub : ((∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)) -
              MvPolynomial.C (b (B.rows k) : ℚ)).coeff e =
              (∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)).coeff e -
              (MvPolynomial.C (b (B.rows k) : ℚ)).coeff e := by
            simp
          rw [hsub, coeff_sum, coeff_C, ite_eq_right (Ne.symm he0), sub_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_mul, rename_C, rename_X]
          have hmon : (MvPolynomial.C (B.D k j : ℚ) * X j.castSucc : MvPolynomial (Fin (I.card + 1)) ℚ) =
              monomial (Finsupp.single j.castSucc 1) (B.D k j : ℚ) := by
            simpa using (MvPolynomial.C_mul_X_pow_eq_monomial (s := j.castSucc) (n := 1)
              (a := (B.D k j : ℚ)))
          rw [hmon, coeff_monomial, ite_eq_right (fun h => he1 ⟨j, h.symm⟩)]
    | inr l =>
      intro e he
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, he⟩)))

/-- Dependence of `aug w b` on `b`: only the constant term of each linear equation varies with `b`. -/
theorem aug_coeff_cases (w : RatWeights m) (b : RHS s) (p : Fin (I.card + 1))
    (e : Fin (I.card + 1) →₀ ℕ) :
    (B.aug w b p).coeff e = (B.aug w 0 p).coeff e ∨
      ∃ k : Fin (rank A I), (B.aug w b p).coeff e = -(b (B.rows k) : ℚ) := by
  refine Fin.lastCases ?_ (fun i => ?_) p
  · rw [aug_last, aug_last]; exact Or.inl rfl
  · rw [aug_castSucc, aug_castSucc, eqs, eqs]
    cases (splitEquiv A I).symm i with
    | inl k =>
      by_cases he0 : e = 0
      · right
        refine ⟨k, ?_⟩
        subst he0
        dsimp only [linEq]
        rw [map_sub, map_sum, rename_C]
        have hsub : ((∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)) -
            (MvPolynomial.C (b (B.rows k) : ℚ) : MvPolynomial (Fin (I.card + 1)) ℚ)).coeff 0 =
            (∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)).coeff 0 -
            (MvPolynomial.C (b (B.rows k) : ℚ) : MvPolynomial (Fin (I.card + 1)) ℚ).coeff 0 := by simp
        rw [hsub, coeff_sum, coeff_C, ite_eq_left rfl]
        have hzero : ∑ x : Fin I.card,
            ((rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_mul, rename_C, rename_X]
          have hmon : (MvPolynomial.C (B.D k j : ℚ) * X j.castSucc : MvPolynomial (Fin (I.card + 1)) ℚ) =
              monomial (Finsupp.single j.castSucc 1) (B.D k j : ℚ) := by
            simpa using (MvPolynomial.C_mul_X_pow_eq_monomial (s := j.castSucc) (n := 1)
              (a := (B.D k j : ℚ)))
          rw [hmon, coeff_monomial, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)]
        rw [hzero, zero_sub]
      · left
        dsimp only [linEq]
        rw [map_sub, map_sum, rename_C, map_sub, map_sum, rename_C]
        have h1 : ((∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)) -
            MvPolynomial.C (b (B.rows k) : ℚ)).coeff e =
            (∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)).coeff e -
            (MvPolynomial.C (b (B.rows k) : ℚ)).coeff e := by simp
        have h2 : ((∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)) -
            MvPolynomial.C ((0 : RHS s) (B.rows k) : ℚ)).coeff e =
            (∑ x : Fin I.card, (rename Fin.castSucc) (MvPolynomial.C (B.D k x : ℚ) * X x)).coeff e -
            (MvPolynomial.C ((0 : RHS s) (B.rows k) : ℚ)).coeff e := by simp
        rw [h1, h2, coeff_C, coeff_C, ite_eq_right (Ne.symm he0), ite_eq_right (Ne.symm he0)]
    | inr l => exact Or.inl rfl

/-! ### Evaluation of linear and binomial equations -/

theorem aeval_linEq {K : Type*} [CommRing K] [Algebra ℚ K] (b : RHS s) (k : Fin (rank A I))
    (x : Fin I.card → K) :
    aeval x (B.linEq b k) = (∑ j : Fin I.card, (B.D k j : K) * x j) - (b (B.rows k) : K) := by
  simp [linEq, map_sub, map_sum, map_mul, aeval_X]

theorem aeval_binEq {K : Type*} [CommRing K] [Algebra ℚ K] (w : RatWeights m)
    (l : Fin (dim A I)) (x : Fin I.card → K) :
    let c : Fin I.card → ℤ := fun j => B.C j l
    aeval x (B.binEq w l) =
      (∏ j : Fin I.card, algebraMap ℚ K (wI (I := I) w j) ^ negPart c j) *
        (∏ j : Fin I.card, x j ^ posPart c j) -
      (∏ j : Fin I.card, algebraMap ℚ K (wI (I := I) w j) ^ posPart c j) *
        (∏ j : Fin I.card, x j ^ negPart c j) := by
  simp [binEq, wPow, xMonom, map_sub, map_mul, map_prod, map_pow, aeval_X]

/-- On positive real points, a binomial equation is equivalent to the multiplicative ratio being `1`. -/
theorem aeval_binEq_eq_zero_iff {w : RatWeights m} {l : Fin (dim A I)} {x : Fin I.card → ℝ}
    (hx : ∀ j, 0 < x j) :
    aeval x (B.binEq w l) = 0 ↔
      ∏ j : Fin I.card, (x j / (wI (I := I) w j : ℝ)) ^ B.C j l = 1 := by
  set c : Fin I.card → ℤ := fun j => B.C j l
  have hw : ∀ j, (0 : ℝ) < (wI (I := I) w j : ℝ) := fun j => by
    exact_mod_cast wI_pos (I := I) w j
  have h1 : ∏ j : Fin I.card, (x j / (wI (I := I) w j : ℝ)) ^ c j =
      ((∏ j : Fin I.card, (wI (I := I) w j : ℝ) ^ negPart c j) *
        (∏ j : Fin I.card, x j ^ posPart c j)) /
      ((∏ j : Fin I.card, (wI (I := I) w j : ℝ) ^ posPart c j) *
        (∏ j : Fin I.card, x j ^ negPart c j)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hxj : x j ≠ 0 := (hx j).ne'
    have hwj : (wI (I := I) w j : ℝ) ≠ 0 := (hw j).ne'
    rw [← posPart_sub_negPart c j, zpow_sub₀ (div_ne_zero hxj hwj), zpow_natCast, zpow_natCast,
      div_pow, div_pow]
    field_simp
  have hden : 0 < (∏ j : Fin I.card, (wI (I := I) w j : ℝ) ^ posPart c j) *
      (∏ j : Fin I.card, x j ^ negPart c j) :=
    mul_pos (Finset.prod_pos fun j _ => pow_pos (hw j) _)
      (Finset.prod_pos fun j _ => pow_pos (hx j) _)
  rw [aeval_binEq, h1, sub_eq_zero, div_eq_one_iff_eq hden.ne']
  rfl

/-- On positive real points, a binomial equation is equivalent to logarithmic orthogonality. -/
theorem aeval_binEq_eq_zero_iff_log {w : RatWeights m} {l : Fin (dim A I)} {x : Fin I.card → ℝ}
    (hx : ∀ j, 0 < x j) :
    aeval x (B.binEq w l) = 0 ↔
      ∑ j : Fin I.card, (B.C j l : ℝ) * Real.log (x j / (wI (I := I) w j : ℝ)) = 0 := by
  have hp : ∀ j : Fin I.card, 0 < x j / (wI (I := I) w j : ℝ) := fun j =>
    div_pos (hx j) (by exact_mod_cast wI_pos (I := I) w j)
  rw [B.aeval_binEq_eq_zero_iff hx]
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_prod fun j _ => (zpow_pos (hp j) _).ne', Real.log_one] at hlog
    simpa [Real.log_zpow] using hlog
  · intro h
    refine Real.eq_one_of_pos_of_log_eq_zero (Finset.prod_pos fun j _ => zpow_pos (hp j) _) ?_
    rw [Real.log_prod fun j _ => (zpow_pos (hp j) _).ne']
    simpa [Real.log_zpow] using h

/-! ### Characterization of the fit as the unique positive real solution -/

/-- The fit restricted to `I` is a positive real solution of the polynomial system `F_b`. -/
theorem fit_solves {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) :
    (∀ j : Fin I.card, 0 < f.a (listed I j)) ∧
    ∀ p : Fin I.card, aeval (fun j => f.a (listed I j)) (B.eqs w b p) = 0 := by
  have hpos : ∀ j : Fin I.card, 0 < f.a (listed I j) := fun j =>
    f.pos (hI ▸ (I.equivFin.symm j).property)
  refine ⟨hpos, fun p => ?_⟩
  rw [← (splitEquiv A I).apply_symm_apply p]
  cases (splitEquiv A I).symm p with
  | inl k =>
    rw [eqs_inl, aeval_linEq, sub_eq_zero]
    have hf := congrFun f.feasible.2 (B.rows k)
    have hmul := congrFun (listed_mulVec (realMat A.A) I fun i hi => f.zero_off (hI ▸ hi)) (B.rows k)
    have hlin : (realMat A.A *ᵥ f.a) (B.rows k) = (b (B.rows k) : ℝ) := hf
    rw [← hmul] at hlin
    simpa [D, colsMat, realMat, mulVec, dotProduct] using hlin
  | inr l =>
    rw [eqs_inr, B.aeval_binEq_eq_zero_iff hpos]
    have hbin := f.binomial (B.colMove_kernel hI l)
    rw [hI] at hbin
    rw [← hbin, ← Finset.prod_coe_sort I]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans
      (Equiv.prod_comp I.equivFin.symm
        (fun i : ↥I => (f.a i.val / w.toReal.val i.val) ^ B.colMove l i.val))
    rw [← B.colMove_listed l j]
    simp [listed, wI, RatWeights.toReal]

/-- Converse: any positive real solution of `F_b` extends by zero outside `I` to the unique fit. -/
theorem fit_of_pos_sol {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    {x : Fin I.card → ℝ} (hx : ∀ j, 0 < x j)
    (hsol : ∀ p : Fin I.card, aeval x (B.eqs w b p) = 0) :
    Function.extend (listed I) x 0 = (F.fit w.toReal).a := by
  set xExt : Fin m → ℝ := Function.extend (listed I) x 0
  have hx_listed : ∀ j : Fin I.card, xExt (listed I j) = x j := fun j =>
    (listed_inj I).extend_apply _ _ j
  have hx_off : ∀ i ∉ I, xExt i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ (I.equivFin.symm j).property)
  have hfeas : A.realFeasible b xExt := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ I
      · obtain ⟨j, rfl⟩ := listed_surj hi
        rw [hx_listed j]
        exact (hx j).le
      · rw [hx_off i hi]
    · obtain ⟨u, hu, -, hu0⟩ := F.interior
      have hu_off : ∀ i ∉ I, u i = 0 := fun i hi => hu0 i (hI ▸ hi)
      have hDx : realMat B.D *ᵥ x = fun k => (b (B.rows k) : ℝ) := by
        funext k
        have hk := hsol (splitEquiv A I (.inl k))
        rw [eqs_inl, aeval_linEq, sub_eq_zero] at hk
        simpa [realMat, mulVec, dotProduct] using hk
      have hAu : realMat (colsMat A I) *ᵥ (u ∘ listed I) = fun i => (b i : ℝ) := by
        have := listed_mulVec (realMat A.A) I hu_off
        exact this.trans hu.2
      have hDu : realMat B.D *ᵥ (u ∘ listed I) = fun k => (b (B.rows k) : ℝ) := by
        funext k
        simpa [D, realMat, mulVec, dotProduct] using congrFun hAu (B.rows k)
      have hdiffD : realMat B.D *ᵥ (x - u ∘ listed I) = 0 := by
        rw [mulVec_sub, hDx, hDu, sub_self]
      have hdiffA : realMat (colsMat A I) *ᵥ (x - u ∘ listed I) = 0 :=
        (B.ker_D_eq _).mp hdiffD
      have hAx : realMat (colsMat A I) *ᵥ x = fun i => (b i : ℝ) := by
        rw [mulVec_sub, sub_eq_zero] at hdiffA
        exact hdiffA.trans hAu
      have hcomp : xExt ∘ listed I = x := funext hx_listed
      change realMat A.A *ᵥ xExt = fun i => (b i : ℝ)
      rw [← listed_mulVec (realMat A.A) I hx_off, hcomp]
      exact hAx
  have hx_pos : ∀ i ∈ F.I, 0 < xExt i := by
    intro i hi
    obtain ⟨j, rfl⟩ := listed_surj (hI ▸ hi)
    rw [hx_listed j]
    exact hx j
  have hstat : ∀ c : Fin m → ℝ, (A.A.map Int.cast) *ᵥ c = 0 → (∀ i ∉ F.I, c i = 0) →
      ∑ i ∈ F.I, c i * Real.log (xExt i / w.toReal.val i) = 0 := by
    intro c hc hc0
    have hcI : c ∘ listed I ∈ LinearMap.ker (realMat (colsMat A I)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      exact (listed_mulVec (realMat A.A) I fun i hi => hc0 i (hI ▸ hi)).trans hc
    rw [← B.realRange] at hcI
    obtain ⟨z, hz⟩ := hcI
    have hlog : ∀ l : Fin (dim A I),
        ∑ j : Fin I.card, (B.C j l : ℝ) * Real.log (x j / (wI (I := I) w j : ℝ)) = 0 := by
      intro l
      have hl := hsol (splitEquiv A I (.inr l))
      rw [eqs_inr] at hl
      exact (B.aeval_binEq_eq_zero_iff_log hx).mp hl
    rw [hI, ← Finset.sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
    calc ∑ j : Fin I.card, c (listed I j) * Real.log (xExt (listed I j) / w.toReal.val (listed I j))
        = ∑ j : Fin I.card, (∑ l : Fin (dim A I), (B.C j l : ℝ) * z l) *
            Real.log (x j / (wI (I := I) w j : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcj := congrFun hz j
          simp only [mulVecLin_apply, realMat, mulVec, dotProduct, map_apply,
            Function.comp_apply] at hcj
          rw [← hcj, hx_listed j]
          rfl
      _ = ∑ l : Fin (dim A I), z l *
            (∑ j : Fin I.card, (B.C j l : ℝ) * Real.log (x j / (wI (I := I) w j : ℝ))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by
          simp [hlog]
  let g : Fit F w.toReal := Fit.ofStationary hfeas hx_pos hstat
  exact Fit.unique g (F.fit w.toReal)

theorem pos_sol_unique {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    {x : Fin I.card → ℝ} (hx : ∀ j, 0 < x j)
    (hsol : ∀ p : Fin I.card, aeval x (B.eqs w b p) = 0) (j : Fin I.card) :
    x j = (F.fit w.toReal).a (listed I j) := by
  have h := congrFun (B.fit_of_pos_sol hI hx hsol) (listed I j)
  rwa [(listed_inj I).extend_apply] at h

/-! ### Diagonal Jacobian formula and invertibility (Lemma 9.2) -/

/-- At a positive real solution of `binEq`, the derivative of `binEq l` in coordinate `j` is
`v_l * C_{j,l} / x_j`, with positive common monomial value `v_l`. -/
theorem jac_bin_at_pos {w : RatWeights m} {l : Fin (dim A I)} {x : Fin I.card → ℝ}
    (hx : ∀ j, 0 < x j) (hbin : aeval x (B.binEq w l) = 0) (j : Fin I.card) :
    let c : Fin I.card → ℤ := fun i => B.C i l
    let v : ℝ := (∏ i : Fin I.card, (wI (I := I) w i : ℝ) ^ negPart c i) *
      (∏ i : Fin I.card, x i ^ posPart c i)
    0 < v ∧ aeval x (B.jac w (splitEquiv A I (.inr l)) j) = v * (B.C j l : ℝ) / x j := by
  intro c v
  have hw : ∀ i, (0 : ℝ) < (wI (I := I) w i : ℝ) := fun i => by
    exact_mod_cast wI_pos (I := I) w i
  have hv_pos : 0 < v :=
    mul_pos (Finset.prod_pos fun i _ => pow_pos (hw i) _)
      (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  have hv_eq : (∏ i : Fin I.card, (wI (I := I) w i : ℝ) ^ posPart c i) *
      (∏ i : Fin I.card, x i ^ negPart c i) = v := by
    rw [aeval_binEq, sub_eq_zero] at hbin
    exact hbin.symm
  refine ⟨hv_pos, ?_⟩
  rw [jac_inr, binEq, map_sub, pderiv_mul, pderiv_C, zero_mul, zero_add,
    pderiv_mul, pderiv_C, zero_mul, zero_add]
  have hmul : aeval x (MvPolynomial.C (wPow (I := I) w (negPart c)) * pderiv j (xMonom (posPart c)) -
      MvPolynomial.C (wPow (I := I) w (posPart c)) * pderiv j (xMonom (negPart c))) * x j =
      v * (B.C j l : ℝ) := by
    simp only [xMonom]
    rw [map_sub, map_mul, map_mul, sub_mul, mul_assoc, mul_assoc,
      aeval_pderiv_prod_pow_mul (posPart c) x j,
      aeval_pderiv_prod_pow_mul (negPart c) x j]
    have hw1 : (aeval x) (MvPolynomial.C (wPow (I := I) w (negPart c))) =
        ∏ i : Fin I.card, (wI (I := I) w i : ℝ) ^ negPart c i := by
      simp [wPow]
    have hw2 : (aeval x) (MvPolynomial.C (wPow (I := I) w (posPart c))) =
        ∏ i : Fin I.card, (wI (I := I) w i : ℝ) ^ posPart c i := by
      simp [wPow]
    rw [hw1, hw2]
    have hcast : ((posPart c j : ℝ) - (negPart c j : ℝ)) = (B.C j l : ℝ) := by
      exact_mod_cast posPart_sub_negPart c j
    calc (∏ i, (wI (I := I) w i : ℝ) ^ negPart c i) * ((posPart c j : ℝ) * ∏ i, x i ^ posPart c i) -
          (∏ i, (wI (I := I) w i : ℝ) ^ posPart c i) * ((negPart c j : ℝ) * ∏ i, x i ^ negPart c i)
        = (posPart c j : ℝ) * v - (negPart c j : ℝ) *
            ((∏ i, (wI (I := I) w i : ℝ) ^ posPart c i) * ∏ i, x i ^ negPart c i) := by
          simp only [v]; ring
      _ = v * ((posPart c j : ℝ) - (negPart c j : ℝ)) := by rw [hv_eq]; ring
      _ = v * (B.C j l : ℝ) := by rw [hcast]
  exact eq_div_of_mul_eq (hx j).ne' hmul

/-- **Lemma 9.2.** At any positive real solution of the binomial equations, the Jacobian matrix
`DF(x)` is invertible over `ℝ`, hence `Δ(x) ≠ 0`. -/
theorem jac_det_ne_zero {w : RatWeights m} {x : Fin I.card → ℝ} (hx : ∀ j, 0 < x j)
    (hbin : ∀ l : Fin (dim A I), aeval x (B.binEq w l) = 0) :
    aeval x (B.delta w) ≠ 0 := by
  set J : Matrix (Fin I.card) (Fin I.card) ℝ := (B.jac w).map (aeval x)
  have hdet : aeval x (B.delta w) = J.det := by
    unfold delta
    exact RingHom.map_det (aeval x).toRingHom (B.jac w)
  rw [hdet]
  suffices hker : Function.Injective J.mulVec by
    have hu : IsUnit J := Matrix.mulVec_injective_iff_isUnit.mp hker
    exact (Matrix.isUnit_iff_isUnit_det J).mp hu |>.ne_zero
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  have hD : realMat B.D *ᵥ h = 0 := by
    funext k
    have hk := congrFun hh (splitEquiv A I (.inl k))
    simpa [J, jac_inl, realMat, mulVec, dotProduct] using hk
  have hA : h ∈ LinearMap.ker (realMat (colsMat A I)).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact (B.ker_D_eq h).mp hD
  rw [← B.realRange] at hA
  obtain ⟨z, hz⟩ := hA
  have horth : ∀ l : Fin (dim A I), ∑ j : Fin I.card, (B.C j l : ℝ) * (h j / x j) = 0 := by
    intro l
    have hl := congrFun hh (splitEquiv A I (.inr l))
    simp only [mulVecLin_apply, mulVec, dotProduct, J, map_apply, Pi.zero_apply] at hl
    set c : Fin I.card → ℤ := fun i => B.C i l
    set v : ℝ := (∏ i : Fin I.card, (wI (I := I) w i : ℝ) ^ negPart c i) *
      (∏ i : Fin I.card, x i ^ posPart c i)
    have hv_pos : 0 < v :=
      mul_pos (Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast wI_pos (I := I) w i) _)
        (Finset.prod_pos fun i _ => pow_pos (hx i) _)
    have hl' : v * ∑ j : Fin I.card, (B.C j l : ℝ) * (h j / x j) = 0 := by
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(B.jac_bin_at_pos hx (hbin l) j).2]
      ring
    exact (mul_eq_zero.mp hl').resolve_left hv_pos.ne'
  have hquad : ∑ j : Fin I.card, h j * h j / x j = 0 := by
    calc ∑ j : Fin I.card, h j * h j / x j
        = ∑ j : Fin I.card, (∑ l : Fin (dim A I), (B.C j l : ℝ) * z l) * (h j / x j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hhj := congrFun hz j
          simp only [mulVecLin_apply, realMat, mulVec, dotProduct, map_apply] at hhj
          rw [← hhj]
          ring
      _ = ∑ l : Fin (dim A I), z l * ∑ j : Fin I.card, (B.C j l : ℝ) * (h j / x j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [horth]
  funext j
  have hterm : h j * h j / x j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      div_nonneg (mul_self_nonneg (h i)) (hx i).le).mp hquad j (Finset.mem_univ j)
  have hsq : h j * h j = 0 := (div_eq_zero_iff.mp hterm).resolve_right (hx j).ne'
  exact mul_self_eq_zero.mp hsq

theorem jac_isUnit {w : RatWeights m} {x : Fin I.card → ℝ} (hx : ∀ j, 0 < x j)
    (hbin : ∀ l : Fin (dim A I), aeval x (B.binEq w l) = 0) :
    IsUnit ((B.jac w).map (aeval x)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : ((B.jac w).map (aeval x)).det = aeval x (B.delta w) := by
    simpa [delta] using (RingHom.map_det (aeval x).toRingHom (B.jac w)).symm
  rw [hdet]
  exact B.jac_det_ne_zero hx hbin

theorem aeval_ofReal {n : ℕ} (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℚ) :
    aeval (fun i => (x i : ℂ)) p = (aeval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem jac_det_ne_zero_complex {w : RatWeights m} {x : Fin I.card → ℝ} (hx : ∀ j, 0 < x j)
    (hbin : ∀ l : Fin (dim A I), aeval x (B.binEq w l) = 0) :
    aeval (fun j => (x j : ℂ)) (B.delta w) ≠ 0 := by
  rw [aeval_ofReal]
  exact Complex.ofReal_ne_zero.mpr (B.jac_det_ne_zero hx hbin)

theorem fit_delta_ne_zero {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) :
    aeval (fun j => f.a (listed I j)) (B.delta w) ≠ 0 := by
  obtain ⟨hpos, hsol⟩ := B.fit_solves hI f
  exact B.jac_det_ne_zero hpos fun l => by simpa [eqs_inr] using hsol (splitEquiv A I (.inr l))

theorem fit_jac_isUnit {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) :
    IsUnit ((B.jac w).map (aeval (fun j => f.a (listed I j)))) := by
  obtain ⟨hpos, hsol⟩ := B.fit_solves hI f
  exact B.jac_isUnit hpos fun l => by simpa [eqs_inr] using hsol (splitEquiv A I (.inr l))

/-! ### Fit lifting and uniqueness of the auxiliary variable (Section 9.5) -/

/-- The lift `(a, 1 / Δ(a))` of the fit into the augmented variables `Fin (|I| + 1)`. -/
def fitLift (w : RatWeights m) {b : RHS s} {F : Face A b} (_hI : F.I = I)
    (f : Fit F w.toReal) : Fin (I.card + 1) → ℝ :=
  Fin.snoc (fun j => f.a (listed I j)) (aeval (fun j => f.a (listed I j)) (B.delta w))⁻¹

@[simp] theorem fitLift_castSucc (w : RatWeights m) {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) (j : Fin I.card) :
    B.fitLift w hI f j.castSucc = f.a (listed I j) :=
  Fin.snoc_castSucc _ _ j

@[simp] theorem fitLift_last (w : RatWeights m) {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) :
    B.fitLift w hI f (Fin.last I.card) = (aeval (fun j => f.a (listed I j)) (B.delta w))⁻¹ :=
  Fin.snoc_last _ _

theorem fitLift_solves {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) (p : Fin (I.card + 1)) :
    aeval (B.fitLift w hI f) (B.aug w b p) = 0 := by
  have hcomp : B.fitLift w hI f ∘ Fin.castSucc = fun j => f.a (listed I j) :=
    funext (B.fitLift_castSucc w hI f)
  refine Fin.lastCases ?_ (fun i => ?_) p
  · rw [aug_last, map_sub, map_mul, aeval_X, aeval_rename, hcomp, map_one, fitLift_last,
      inv_mul_cancel₀ (B.fit_delta_ne_zero hI f), sub_self]
  · rw [aug_castSucc, aeval_rename, hcomp]
    exact (B.fit_solves hI f).2 i

theorem fitLift_solves_list {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) {g : MvPolynomial (Fin (I.card + 1)) ℚ} (hg : g ∈ B.augList w b) :
    aeval (B.fitLift w hI f) g = 0 := by
  obtain ⟨p, rfl⟩ := B.mem_augList.mp hg
  exact B.fitLift_solves hI f p

/-- Complex embedding of the lifted fit. -/
def fitLiftC (w : RatWeights m) {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) : Fin (I.card + 1) → ℂ :=
  fun i => (B.fitLift w hI f i : ℂ)

theorem fitLiftC_mem_zeroSetC {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) :
    B.fitLiftC w hI f ∈ B.zeroSetC w b := by
  intro p
  show aeval (fun i => (B.fitLift w hI f i : ℂ)) (B.aug w b p) = 0
  rw [aeval_ofReal, B.fitLift_solves hI f p, Complex.ofReal_zero]

theorem zeroSetC_nonempty {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I) :
    (B.zeroSetC w b).Nonempty :=
  ⟨B.fitLiftC w hI (F.fit w.toReal), B.fitLiftC_mem_zeroSetC hI (F.fit w.toReal)⟩

/-- At every solution of the augmented system over any field `K`, `Δ(x) ≠ 0` and `t = Δ(x)⁻¹`. -/
theorem aug_delta_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {w : RatWeights m} {b : RHS s}
    {z : Fin (I.card + 1) → K} (hz : ∀ p, aeval z (B.aug w b p) = 0) :
    aeval (z ∘ Fin.castSucc) (B.delta w) ≠ 0 := by
  have h := hz (Fin.last I.card)
  rw [aug_last, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at h
  exact right_ne_zero_of_mul_eq_one h

theorem aug_last_eq_inv {K : Type*} [Field K] [Algebra ℚ K] {w : RatWeights m} {b : RHS s}
    {z : Fin (I.card + 1) → K} (hz : ∀ p, aeval z (B.aug w b p) = 0) :
    z (Fin.last I.card) = (aeval (z ∘ Fin.castSucc) (B.delta w))⁻¹ := by
  have h := hz (Fin.last I.card)
  rw [aug_last, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The lifted fit is the unique real solution of the augmented system with positive `x`-coordinates. -/
theorem aug_pos_sol_unique {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) {z : Fin (I.card + 1) → ℝ}
    (hz : ∀ p, aeval z (B.aug w b p) = 0) (hpos : ∀ j : Fin I.card, 0 < z j.castSucc) :
    z = B.fitLift w hI f := by
  have hsol : ∀ p : Fin I.card, aeval (z ∘ Fin.castSucc) (B.eqs w b p) = 0 := by
    intro p
    have hp := hz p.castSucc
    rwa [aug_castSucc, aeval_rename] at hp
  have hx : ∀ j : Fin I.card, z j.castSucc = f.a (listed I j) := by
    intro j
    rw [Fit.unique f (F.fit w.toReal)]
    exact B.pos_sol_unique hI hpos hsol j
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [B.aug_last_eq_inv hz, fitLift_last]
    have hcomp : z ∘ Fin.castSucc = fun j => f.a (listed I j) := funext hx
    rw [hcomp]
  · rw [fitLift_castSucc, hx j]

/-! ### Block Jacobian of the augmented system and finiteness (Lemma 9.3) -/

/-- The Jacobian matrix of the augmented system `aug w b`. -/
def augJac (w : RatWeights m) (b : RHS s) :
    Matrix (Fin (I.card + 1)) (Fin (I.card + 1)) (MvPolynomial (Fin (I.card + 1)) ℚ) :=
  Matrix.of fun p q => pderiv q (B.aug w b p)

/-- The augmented Jacobian has block-triangular form with determinant `Δ(x)²`. -/
theorem augJac_det (w : RatWeights m) (b : RHS s) :
    (B.augJac w b).det = rename Fin.castSucc (B.delta w) ^ 2 := by
  let e : Fin (I.card + 1) ≃ Fin I.card ⊕ Unit :=
    (finSumFinEquiv (m := I.card) (n := 1)).symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
  have he_inl : ∀ i : Fin I.card, e.symm (.inl i) = i.castSucc := by
    intro i
    ext
    simp [e, finSumFinEquiv_apply_left]
  have he_inr : e.symm (.inr ()) = Fin.last I.card := by
    ext
    simp [e, finSumFinEquiv_apply_right]
  have hnot : Fin.last I.card ∉ Set.range (Fin.castSucc : Fin I.card → Fin (I.card + 1)) := by
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi
  let M_tl : Matrix (Fin I.card) (Fin I.card) (MvPolynomial (Fin (I.card + 1)) ℚ) :=
    (B.jac w).map (rename Fin.castSucc)
  let M_bl : Matrix Unit (Fin I.card) (MvPolynomial (Fin (I.card + 1)) ℚ) :=
    Matrix.of fun _ j => X (Fin.last I.card) * rename Fin.castSucc (pderiv j (B.delta w))
  let M_br : Matrix Unit Unit (MvPolynomial (Fin (I.card + 1)) ℚ) :=
    Matrix.of fun _ _ => rename Fin.castSucc (B.delta w)
  have hblock : Matrix.reindex e e (B.augJac w b) = Matrix.fromBlocks M_tl 0 M_bl M_br := by
    refine Matrix.ext fun p q => ?_
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he_inl, augJac, of_apply,
          aug_castSucc, Matrix.fromBlocks_apply₁₁, M_tl, map_apply]
        rw [pderiv_rename (Fin.castSucc_injective I.card), B.pderiv_eqs]
      | inr u =>
        cases u
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he_inl, he_inr, augJac, of_apply,
          aug_castSucc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact pderiv_rename_eq_zero_of_notMem_range hnot _
    | inr u =>
      cases u
      cases q with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he_inl, he_inr, augJac, of_apply,
          aug_last, Matrix.fromBlocks_apply₂₁, M_bl]
        rw [map_sub, Derivation.map_one_eq_zero, sub_zero, pderiv_mul, pderiv_X,
          pderiv_rename (Fin.castSucc_injective I.card)]
        have hne : Fin.last I.card ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp [hne]
      | inr v =>
        cases v
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he_inr, augJac, of_apply,
          aug_last, Matrix.fromBlocks_apply₂₂, M_br]
        rw [map_sub, Derivation.map_one_eq_zero, sub_zero, pderiv_mul, pderiv_X, Pi.single_eq_same,
          one_mul, pderiv_rename_eq_zero_of_notMem_range hnot, mul_zero, add_zero]
  rw [← Matrix.det_reindex_self e (B.augJac w b), hblock, Matrix.det_fromBlocks_zero₁₂]
  have htl : M_tl.det = rename Fin.castSucc (B.delta w) := by
    unfold M_tl delta
    exact (RingHom.map_det (rename Fin.castSucc).toRingHom (B.jac w)).symm
  have hbr : M_br.det = rename Fin.castSucc (B.delta w) := by
    simp [M_br, Matrix.det_unique]
  rw [htl, hbr, pow_two]

/-- **Lemma 9.3, part 1.** The complex zero set `V_ℂ(J)` is finite. -/
theorem zeroSetC_finite (w : RatWeights m) (b : RHS s) : (B.zeroSetC w b).Finite := by
  let G : Fin (I.card + 1) → MvPolynomial (Fin (I.card + 1)) ℂ :=
    fun p => map (algebraMap ℚ ℂ) (B.aug w b p)
  have hset : B.zeroSetC w b = {z : Fin (I.card + 1) → ℂ | ∀ p, eval z (G p) = 0} := by
    ext z
    simp [zeroSetC, G, eval_map, aeval_def]
  rw [hset]
  refine finite_of_jacobian_det_ne_zero G fun z hz => ?_
  have hz' : ∀ p, aeval z (B.aug w b p) = 0 := fun p => by
    simpa [G, eval_map, aeval_def] using hz p
  have hmat : (Matrix.of fun p q => eval z (pderiv q (G p))) = (B.augJac w b).map (aeval z) := by
    ext p q
    simp [G, augJac, eval_pderiv_map]
  have hdet : ((B.augJac w b).map (aeval z)).det = aeval z (B.augJac w b).det := by
    simpa using (RingHom.map_det (aeval z).toRingHom (B.augJac w b)).symm
  rw [hmat, hdet, B.augJac_det, map_pow, aeval_rename]
  exact pow_ne_zero 2 (B.aug_delta_ne_zero hz')

/-- **Lemma 9.3, part 2.** For every coordinate, the rational ideal `J` contains a monic
univariate polynomial over `ℚ`. -/
theorem exists_monic_univariate_mem_augIdeal (w : RatWeights m) (b : RHS s)
    (i : Fin (I.card + 1)) :
    ∃ f : Polynomial ℚ, f.Monic ∧ Polynomial.aeval (X i) f ∈ B.augIdeal w b := by
  have hfin : {z : Fin (I.card + 1) → ℂ | ∀ g ∈ B.augList w b, aeval z g = 0}.Finite := by
    have heq : {z : Fin (I.card + 1) → ℂ | ∀ g ∈ B.augList w b, aeval z g = 0} = B.zeroSetC w b := by
      ext z; exact (B.mem_zeroSetC_iff_list).symm
    rw [heq]
    exact B.zeroSetC_finite w b
  exact exists_univariate_of_finite_zeroSetC (B.augList w b) hfin i

/-- Exact hypothesis form consumed by `Eliminate.eliminantAt` and `Eliminate.exists_uniform_eliminantAt`. -/
theorem exists_univariate_mem_augIdeal (w : RatWeights m) (b : RHS s) (i : Fin (I.card + 1)) :
    ∃ f : Polynomial ℚ, f ≠ 0 ∧
      Polynomial.aeval (X i) f ∈ Ideal.span {x | x ∈ B.augList w b} := by
  obtain ⟨f, hf, hmem⟩ := B.exists_monic_univariate_mem_augIdeal w b i
  exact ⟨f, hf.ne_zero, hmem⟩

/-- Every univariate polynomial in the rational ideal `J` vanishes at the corresponding coordinate
of the lifted fit (and hence at the fitted coordinate `f.a (listed I j)`). -/
theorem fit_root_of_mem_augIdeal {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    (f : Fit F w.toReal) {j : Fin I.card} {p : Polynomial ℚ}
    (hp : Polynomial.aeval (X j.castSucc) p ∈ B.augIdeal w b) :
    Polynomial.aeval (f.a (listed I j)) p = 0 := by
  have heval_zero : aeval (B.fitLift w hI f)
      (Polynomial.aeval (X j.castSucc : MvPolynomial (Fin (I.card + 1)) ℚ) p) = 0 := by
    refine Submodule.span_induction (fun g hg => B.fitLift_solves_list hI f hg) (by simp)
      (fun _ _ _ _ hx hy => by simp [map_add, hx, hy])
      (fun a _ _ hx => by simp [map_mul, hx]) hp
  have hcomp : aeval (B.fitLift w hI f)
      (Polynomial.aeval (X j.castSucc : MvPolynomial (Fin (I.card + 1)) ℚ) p) =
      Polynomial.aeval (f.a (listed I j)) p := by
    rw [aeval_poly_aeval_X, fitLift_castSucc]
  exact hcomp.symm.trans heval_zero

theorem natDegree_pos_of_mem_augIdeal {w : RatWeights m} {b : RHS s} {F : Face A b} (hI : F.I = I)
    {j : Fin I.card} {p : Polynomial ℚ} (hp0 : p ≠ 0)
    (hp : Polynomial.aeval (X j.castSucc) p ∈ B.augIdeal w b) :
    0 < p.natDegree := by
  by_contra h
  have hdeg : p.natDegree = 0 := Nat.le_zero.mp (not_lt.mp h)
  have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hroot := B.fit_root_of_mem_augIdeal hI (F.fit w.toReal) hp
  rw [hC, Polynomial.aeval_C] at hroot
  have h0 : p.coeff 0 = 0 := (algebraMap ℚ ℝ).injective (by simpa using hroot)
  rw [h0, map_zero] at hC
  exact hp0 hC

end Basis

end

end EntropyFiber.FitSystem
