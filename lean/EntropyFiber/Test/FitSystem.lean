module

public import EntropyFiber.FitSystem
public import EntropyFiber.Eliminate
public import EntropyFiber.Test.Fit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace EntropyFiber.Test.FitSystems

open Matrix MvPolynomial FitSystem Circuits

/-! ## Two-cell model (rank 1, dim 1) -/

/-- Two cells with rational weights: Jacobian invertibility, lifting, finiteness, and univariate
membership for the canonical basis. -/
theorem pair_system (n : ℕ) (hn : 0 < n) (w : RatWeights 2) :
    let F := pairFace n hn
    let B := FitSystem.basis pair F.I
    let f := F.fit w.toReal
    IsUnit ((B.jac w).map (aeval fun j => f.a (listed F.I j))) ∧
    B.fitLiftC w rfl f ∈ B.zeroSetC w (tot n) ∧
    (B.zeroSetC w (tot n)).Finite ∧
    ∀ i : Fin (F.I.card + 1), ∃ p : Polynomial ℚ, p.Monic ∧
      Polynomial.aeval (X i) p ∈ B.augIdeal w (tot n) := by
  intro F B f
  exact ⟨B.fit_jac_isUnit rfl f, B.fitLiftC_mem_zeroSetC rfl f,
    B.zeroSetC_finite w (tot n), B.exists_monic_univariate_mem_augIdeal w (tot n)⟩

/-! ## Section 9.14 example: 2×2 table with redundant rows, margins 6, total 12, weights (2,1,1,1) -/

/-- 2×2 table with total row plus all four row/column margin rows (5 rows, rank 3, dim 1). -/
def table2x2 : Model 5 4 :=
  ⟨!![1, 1, 1, 1;
      1, 1, 0, 0;
      0, 0, 1, 1;
      1, 0, 1, 0;
      0, 1, 0, 1], 0, by decide⟩

def tableRHS : RHS 5 := ![12, 6, 6, 6, 6]

def tableWeights : RatWeights 4 := ⟨![2, 1, 1, 1], by intro i; fin_cases i <;> norm_num⟩

def tableFace : Face table2x2 tableRHS :=
  table2x2.face tableRHS (by rw [Model.vertices]; decide +kernel)

theorem tableFace_I : tableFace.I = Finset.univ := by
  rw [Model.face_unique tableFace]
  decide +kernel

theorem table_dim : dim table2x2 tableFace.I = 1 := by
  rw [dim_eq_face_dim tableFace, Face.dim, tableFace_I]
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  let R : Matrix (Fin 5) (↥(Finset.univ : Finset (Fin 4))) ℝ :=
    Matrix.of fun i j => (table2x2.A i j.val : ℝ)
  have hsum : ∀ f : ↥(Finset.univ : Finset (Fin 4)) → ℝ,
      ∑ x : ↥(Finset.univ : Finset (Fin 4)), f x =
        f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ +
        f ⟨2, Finset.mem_univ 2⟩ + f ⟨3, Finset.mem_univ 3⟩ := by
    intro f
    rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm, Fin.sum_univ_four]
    rfl
  have hker : LinearMap.ker R.mulVecLin =
      Submodule.span ℝ {fun j : ↥(Finset.univ : Finset (Fin 4)) =>
        (![1, -1, -1, 1] : Fin 4 → ℝ) j.val} := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v ⟨0, Finset.mem_univ 0⟩, ?_⟩
      have e1 := congrFun hv 1
      have e2 := congrFun hv 2
      have e3 := congrFun hv 3
      simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply] at e1 e2 e3
      rw [hsum] at e1 e2 e3
      norm_num [R, table2x2] at e1 e2 e3
      funext ⟨j, hj⟩
      fin_cases j <;> simp <;> linarith
    · rintro ⟨t, rfl⟩
      funext i
      simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum]
      fin_cases i <;> norm_num [R, table2x2]
  have hfr := R.mulVecLin.finrank_range_add_finrank_ker
  change R.rank + Module.finrank ℝ (LinearMap.ker R.mulVecLin) = _ at hfr
  have hcard_dom : Module.finrank ℝ (↥(Finset.univ : Finset (Fin 4)) → ℝ) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  have hker_dim : Module.finrank ℝ (LinearMap.ker R.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton]
    intro h0
    have := congrFun h0 ⟨0, Finset.mem_univ 0⟩
    norm_num at this
  have hrank : R.rank = 3 := by omega
  change (Finset.univ : Finset (Fin 4)).card - R.rank = 1
  rw [hcard, hrank]

/-- Exact irrational fit of Section 9.14: `(12 - 6√2, 6√2 - 6, 6√2 - 6, 12 - 6√2)`. -/
noncomputable def tableFitPt : Fin 4 → ℝ :=
  ![12 - 6 * Real.sqrt 2, 6 * Real.sqrt 2 - 6, 6 * Real.sqrt 2 - 6, 12 - 6 * Real.sqrt 2]

theorem tableFit_eq : (tableFace.fit tableWeights.toReal).a = tableFitPt := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : ∀ i : Fin 4, 0 < tableFitPt i := by
    intro i; fin_cases i <;> dsimp [tableFitPt] <;> linarith
  have hfeas : table2x2.realFeasible tableRHS tableFitPt := by
    refine ⟨fun i => (hpos i).le, ?_⟩
    funext i
    fin_cases i <;>
      simp [table2x2, tableRHS, tableFitPt, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  let g : Fit tableFace tableWeights.toReal := Fit.ofStationary hfeas
    (fun i _ => hpos i) fun c hc _ => by
      have e1 : c 0 + c 1 = 0 := by
        simpa [table2x2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hc 1
      have e2 : c 2 + c 3 = 0 := by
        simpa [table2x2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hc 2
      have e3 : c 0 + c 2 = 0 := by
        simpa [table2x2, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hc 3
      have hc1 : c 1 = -c 0 := by linarith
      have hc2 : c 2 = -c 0 := by linarith
      have hc3 : c 3 = c 0 := by linarith
      rw [tableFace_I, Fin.sum_univ_four, hc1, hc2, hc3]
      have h0 : 0 < 12 - 6 * Real.sqrt 2 := by linarith
      have h1 : 0 < 6 * Real.sqrt 2 - 6 := by linarith
      have hratio : ((12 - 6 * Real.sqrt 2) / 2) * (12 - 6 * Real.sqrt 2) =
          (6 * Real.sqrt 2 - 6) * (6 * Real.sqrt 2 - 6) := by
        nlinarith [hsq2]
      have hlog : Real.log ((12 - 6 * Real.sqrt 2) / 2) + Real.log (12 - 6 * Real.sqrt 2) =
          Real.log (6 * Real.sqrt 2 - 6) + Real.log (6 * Real.sqrt 2 - 6) := by
        rw [← Real.log_mul (by positivity) h0.ne', ← Real.log_mul h1.ne' h1.ne', hratio]
      simp only [tableFitPt, tableWeights, RatWeights.toReal, cons_val_zero, cons_val_one,
        cons_val, Rat.cast_ofNat, Rat.cast_one, div_one]
      calc c 0 * Real.log ((12 - 6 * Real.sqrt 2) / 2) + -c 0 * Real.log (6 * Real.sqrt 2 - 6) +
            -c 0 * Real.log (6 * Real.sqrt 2 - 6) + c 0 * Real.log (12 - 6 * Real.sqrt 2)
          = c 0 * ((Real.log ((12 - 6 * Real.sqrt 2) / 2) + Real.log (12 - 6 * Real.sqrt 2)) -
              (Real.log (6 * Real.sqrt 2 - 6) + Real.log (6 * Real.sqrt 2 - 6))) := by ring
        _ = 0 := by rw [hlog, sub_self, mul_zero]
  exact Fit.unique (tableFace.fit tableWeights.toReal) g

/-- Section 9.14 system: positive real solution recovers `(12 - 6√2, ...)`, Jacobian is invertible,
the fit lifts, `V_ℂ(J)` is finite and nonempty, and every coordinate has a positive-degree
univariate polynomial in `J` vanishing at the exact irrational fit coordinate. -/
theorem table2x2_fitSystem :
    let B := FitSystem.basis table2x2 tableFace.I
    let f := tableFace.fit tableWeights.toReal
    IsUnit ((B.jac tableWeights).map (aeval fun j => f.a (listed tableFace.I j))) ∧
    B.fitLiftC tableWeights rfl f ∈ B.zeroSetC tableWeights tableRHS ∧
    (B.zeroSetC tableWeights tableRHS).Finite ∧
    ∀ j : Fin tableFace.I.card, ∃ p : Polynomial ℚ, p.Monic ∧ 0 < p.natDegree ∧
      Polynomial.aeval (X j.castSucc) p ∈ B.augIdeal tableWeights tableRHS ∧
      Polynomial.aeval (tableFitPt (listed tableFace.I j)) p = 0 := by
  intro B f
  refine ⟨B.fit_jac_isUnit rfl f, B.fitLiftC_mem_zeroSetC rfl f,
    B.zeroSetC_finite tableWeights tableRHS, fun j => ?_⟩
  obtain ⟨p, hp_monic, hp_mem⟩ :=
    B.exists_monic_univariate_mem_augIdeal tableWeights tableRHS j.castSucc
  refine ⟨p, hp_monic, B.natDegree_pos_of_mem_augIdeal rfl hp_monic.ne_zero hp_mem, hp_mem, ?_⟩
  rw [← tableFit_eq]
  exact B.fit_root_of_mem_augIdeal rfl f hp_mem

/-! ## Integer hole (empty fiber, nonempty finite complex zero set) -/

theorem hole_fitSystem (w : RatWeights 3) (F : Face holes ![1, 1]) :
    let B := FitSystem.basis holes F.I
    let f := F.fit w.toReal
    holes.fiber ![1, 1] = ∅ ∧
    IsUnit ((B.jac w).map (aeval fun j => f.a (listed F.I j))) ∧
    (B.zeroSetC w ![1, 1]).Nonempty ∧
    (B.zeroSetC w ![1, 1]).Finite ∧
    ∀ i : Fin (F.I.card + 1), ∃ p : Polynomial ℚ, p ≠ 0 ∧
      Polynomial.aeval (X i) p ∈ Ideal.span {x | x ∈ B.augList w ![1, 1]} := by
  intro B f
  exact ⟨hole.2, B.fit_jac_isUnit rfl f, B.zeroSetC_nonempty rfl,
    B.zeroSetC_finite w ![1, 1], B.exists_univariate_mem_augIdeal w ![1, 1]⟩

/-! ## Degenerate cases: r = 0 (forced zeros) and m₀ = 0 (empty support) -/

theorem forced_zero_fitSystem (w : RatWeights 3) :
    let F := Fits.forcedFace
    let B := FitSystem.basis path F.I
    let f := F.fit w.toReal
    dim path F.I = 0 ∧
    IsUnit ((B.jac w).map (aeval fun j => f.a (listed F.I j))) ∧
    B.fitLiftC w rfl f ∈ B.zeroSetC w ![2, 0] ∧
    (B.zeroSetC w ![2, 0]).Finite := by
  intro F B f
  have hI : F.I = {0} := forced.1
  have hdim : dim path F.I = 0 := by
    rw [dim_eq_face_dim F, Face.dim, hI]
    let R : Matrix (Fin 2) (↥({0} : Finset (Fin 3))) ℝ :=
      Matrix.of fun i j => (path.A i j.val : ℝ)
    have hker : LinearMap.ker R.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      funext ⟨j, hj⟩
      have hj0 : j = 0 := Finset.mem_singleton.mp hj
      subst hj0
      have h0 := congrFun hv 0
      simp only [R, path, mulVecLin_apply, mulVec, dotProduct, of_apply, Pi.zero_apply,
        Finset.univ_unique, Finset.sum_singleton] at h0
      have h1 : (⟨0, hj⟩ : ↥({0} : Finset (Fin 3))) = default := Subsingleton.elim _ _
      rw [h1]
      simpa using h0
    have hfr := R.mulVecLin.finrank_range_add_finrank_ker
    change R.rank + Module.finrank ℝ (LinearMap.ker R.mulVecLin) = _ at hfr
    have hcard : ({0} : Finset (Fin 3)).card = 1 := by decide
    have hdom : Module.finrank ℝ (↥({0} : Finset (Fin 3)) → ℝ) = 1 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
    rw [hker, finrank_bot, add_zero, hdom] at hfr
    change ({0} : Finset (Fin 3)).card - R.rank = 0
    omega
  exact ⟨hdim, B.fit_jac_isUnit rfl f, B.fitLiftC_mem_zeroSetC rfl f,
    B.zeroSetC_finite w ![2, 0]⟩

theorem empty_support_fitSystem (w : RatWeights 3) :
    let F := Fits.zeroFace
    let B := FitSystem.basis path F.I
    let f := F.fit w.toReal
    F.I.card = 0 ∧
    (B.augList w ![0, 0]).length = 1 ∧
    B.fitLiftC w rfl f ∈ B.zeroSetC w ![0, 0] ∧
    (B.zeroSetC w ![0, 0]).Finite ∧
    ∀ i : Fin (F.I.card + 1), ∃ p : Polynomial ℚ, p.Monic ∧
      Polynomial.aeval (X i) p ∈ B.augIdeal w ![0, 0] := by
  intro F B f
  have hI : F.I = ∅ := zero_total.2.2.2.1
  have hcard : F.I.card = 0 := by simp [hI]
  exact ⟨hcard, by rw [B.augList_length, hcard], B.fitLiftC_mem_zeroSetC rfl f,
    B.zeroSetC_finite w ![0, 0], B.exists_monic_univariate_mem_augIdeal w ![0, 0]⟩

/-! ## Integration with EXT-15 (`Eliminate`): uniform elimination bounds and fit root -/

/-- Direct handoff to Ticket 16: `FitSystem` satisfies every hypothesis of
`Eliminate.exists_uniform_eliminantAt`, `Eliminate.eliminantAt_ne_zero`,
`Eliminate.aeval_eliminantAt`, and `Eliminate.natDegree_eliminantAt_pos`. -/
theorem eliminate_handoff {s m : ℕ} (A : Model s m) (I : Finset (Fin m)) (w : RatWeights m) :
    let B := FitSystem.basis A I
    ∃ M D : ℕ, ∀ (b : RHS s) (F : Face A b), F.I = I → ∀ j : Fin I.card,
      let gens := B.augList w b
      let P := Eliminate.eliminantAt j.castSucc gens
      P ≠ 0 ∧ 0 < P.natDegree ∧ P.natDegree ≤ D ∧
      Polynomial.aeval ((F.fit w.toReal).a (listed I j)) P = 0 ∧
      (∀ N, P.coeff N ∈ Eliminate.Reach (Eliminate.coeffs gens) (3 * M + 1)) := by
  intro B
  obtain ⟨M, D, hMD⟩ := Eliminate.exists_uniform_eliminantAt (n := I.card)
    (I.card + 1) (B.augSupport w)
  refine ⟨M, D, fun b F hI j => ?_⟩
  have hlen : (B.augList w b).length ≤ I.card + 1 := (B.augList_length w b).le
  have hsupp : ∀ g ∈ B.augList w b, g.support ⊆ B.augSupport w := fun _ hg =>
    B.augList_support_subset w b hg
  obtain ⟨hfin, hdeg⟩ := hMD ℚ (B.augList w b) hlen hsupp j.castSucc
  have hJ := B.exists_univariate_mem_augIdeal w b j.castSucc
  have hsol : ∀ g ∈ B.augList w b, aeval (B.fitLift w hI (F.fit w.toReal)) g = 0 :=
    fun _ hg => B.fitLift_solves_list hI (F.fit w.toReal) hg
  refine ⟨Eliminate.eliminantAt_ne_zero hJ,
    Eliminate.natDegree_eliminantAt_pos hJ hsol,
    hdeg hJ, ?_, ?_⟩
  · simpa [Basis.fitLift_castSucc] using Eliminate.aeval_eliminantAt hJ hsol
  · intro N
    have hcoeff := Eliminate.coeff_eliminant_mem (fun x => Fin.le_last x)
      (Eliminate.hyp_swap hJ) hfin N
    have hcoeffs_eq : Eliminate.coeffs ((B.augList w b).map
        (rename (Equiv.swap j.castSucc (Fin.last I.card)))) = Eliminate.coeffs (B.augList w b) := by
      ext c
      simp only [Eliminate.coeffs, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, x, rfl⟩
        refine ⟨g, hg, Finsupp.mapDomain (Equiv.swap j.castSucc (Fin.last I.card)) x, ?_⟩
        have hinv := MvPolynomial.coeff_rename_mapDomain (Equiv.swap j.castSucc (Fin.last I.card))
          (Equiv.swap j.castSucc (Fin.last I.card)).injective g
          (Finsupp.mapDomain (Equiv.swap j.castSucc (Fin.last I.card)) x)
        have hmap : Finsupp.mapDomain (Equiv.swap j.castSucc (Fin.last I.card))
            (Finsupp.mapDomain (Equiv.swap j.castSucc (Fin.last I.card)) x) = x := by
          rw [← Finsupp.mapDomain_comp]
          simp
        rw [hmap] at hinv
        exact hinv.symm
      · rintro ⟨g, hg, x, rfl⟩
        refine ⟨rename (Equiv.swap j.castSucc (Fin.last I.card)) g, ⟨g, hg, rfl⟩,
          Finsupp.mapDomain (Equiv.swap j.castSucc (Fin.last I.card)) x, ?_⟩
        exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap j.castSucc (Fin.last I.card))
          (Equiv.swap j.castSucc (Fin.last I.card)).injective g x
    rw [hcoeffs_eq] at hcoeff
    exact hcoeff

end EntropyFiber.Test.FitSystems
