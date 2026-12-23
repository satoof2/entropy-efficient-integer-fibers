module
public import EntropyFiber.Contracts
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Triangulation
open Matrix Module
noncomputable section

variable {s m d : ℕ}

def realMat {ι κ : Type} (A : Matrix ι κ ℤ) := A.map (Int.cast : ℤ → ℝ)

theorem rank_real (A : Matrix (Fin s) (Fin m) ℤ) : (realMat A).rank = A.rank := by
  obtain ⟨_, _, _, h⟩ := A.exists_isHermiteDecomposition
  exact h.rank_map_eq.trans h.rank_eq.symm

structure Lattice (A : Matrix (Fin s) (Fin m) ℤ) (n : ℕ) where
  B : Matrix (Fin m) (Fin n) ℤ
  integral : LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin
  unique : Function.Injective B.mulVec
  realRange : LinearMap.range (realMat B).mulVecLin = LinearMap.ker (realMat A).mulVecLin
  realUnique : Function.Injective (realMat B).mulVec

theorem lattice_exists (A : Matrix (Fin s) (Fin m) ℤ) :
    Nonempty (Lattice A (m - (realMat A).rank)) := by
  let K := LinearMap.ker A.mulVecLin
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin m)) K
  have hn : m - (realMat A).rank = n := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    change A.rank + finrank ℤ K = _ at h
    rw [finrank_eq_card_basis b, Fintype.card_fin, finrank_pi, Fintype.card_fin] at h
    rw [rank_real]
    omega
  rw [hn]
  let B := LinearMap.toMatrix' (K.subtype.comp b.equivFun.symm.toLinearMap)
  have hb (z) : B.mulVec z = (b.equivFun.symm z).val :=
    LinearMap.toMatrix'_mulVec _ _
  have hi : Function.Injective B.mulVec := by
    intro x y h
    rw [hb, hb] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  have hr : LinearMap.range B.mulVecLin = K := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rw [mulVecLin_apply, hb]
      exact (b.equivFun.symm z).property
    · intro hx
      exact ⟨b.equivFun ⟨x,hx⟩, by simp [hb]⟩
  have hz : A * B = 0 := by
    apply Matrix.mulVec_injective
    funext z
    rw [← mulVec_mulVec, hb, zero_mulVec]
    exact (b.equivFun.symm z).property
  have hz' : realMat A * realMat B = 0 := by
    rw [show realMat A * realMat B = realMat (A * B) from
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm, hz]
    ext
    simp [realMat]
  have hB : (realMat B).rank = n := by
    rw [rank_real]
    change finrank ℤ (LinearMap.range B.mulVecLin) = n
    rw [LinearMap.finrank_range_of_inj (show Function.Injective B.mulVecLin from hi)]
    simp
  refine ⟨⟨B, hr, hi, ?_, ?_⟩⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hz', zero_mulVec]
    · have h := (realMat A).mulVecLin.finrank_range_add_finrank_ker
      change (realMat A).rank + _ = _ at h
      rw [finrank_pi, Fintype.card_fin] at h
      change (realMat B).rank = _
      omega
  · change Function.Injective (realMat B).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := (realMat B).mulVecLin.finrank_range_add_finrank_ker
    change (realMat B).rank + _ = _ at h
    rw [finrank_pi, Fintype.card_fin] at h
    omega


open scoped Classical
def Fits {ι : Type} (x : ι → ℝ) (S : Finset ι) := ∀ i, x i ≠ 0 → i ∈ S

def value {ι : Type} [Fintype ι] (v : ι → Fin d → ℤ) (x : ι → ℝ) (k : Fin d) :=
  ∑ i, x i * (v i k : ℝ)

/-- Each allowed coefficient vector lies in a full orthant chart.
Global uniqueness identifies common faces, even on chart boundaries. -/
structure Atlas (n : ℕ) where
  Label : Type
  [finite : Fintype Label]
  ray : Label → Fin n → ℤ
  valid : (Label → ℝ) → Prop
  nn : ∀ x, valid x → 0 ≤ x
  pure : ∀ x, valid x → ∃ S : Finset Label, S.card = n ∧ Fits x S ∧
    ∀ y, 0 ≤ y → Fits y S → valid y
  cover : ∀ z, ∃ x, valid x ∧ value ray x = z
  unique : ∀ x y, valid x → valid y → value ray x = value ray y → x = y

attribute [instance] Atlas.finite

def axes (n : ℕ) : Atlas n where
  Label := Fin n ⊕ Fin n
  ray := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i (-1))
  valid x := 0 ≤ x ∧ ∀ i, x (.inl i) = 0 ∨ x (.inr i) = 0
  nn _ h := h.1
  pure := by
    rintro x ⟨_, h⟩
    let f : Fin n → Fin n ⊕ Fin n := fun i => if x (.inl i) = 0 then .inr i else .inl i
    have hf (i) : Sum.elim id id (f i) = i := by simp [f]; split <;> rfl
    refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ (show
      Function.LeftInverse (Sum.elim id id) f from hf).injective]; simp, ?_, ?_⟩
    · rintro (i|i) hi
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ite_eq_right hi⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ite_eq_left ((h i).resolve_right hi)⟩
    · intro y hy hs
      refine ⟨hy, fun i => ?_⟩
      by_contra! hn
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hs _ hn.1)
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hs _ hn.2)
      have hab : a = b := by rw [← hf a, ← hf b, ha, hb]; rfl
      subst b
      simp [ha] at hb
  cover := by
    intro z
    refine ⟨Sum.elim (fun i => max (z i) 0) (fun i => max (-z i) 0), ⟨?_, ?_⟩, ?_⟩
    · rintro (i|i) <;> simp
    · intro i
      rcases le_total (z i) 0 with h|h
      · exact Or.inl (max_eq_right h)
      · exact Or.inr (max_eq_right (neg_nonpos.mpr h))
    · ext k
      simp [value, Fintype.sum_sum_type, Pi.single_apply, mul_ite]
      grind
  unique := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ h
    have he (k) := congrFun h k
    simp [value, Fintype.sum_sum_type, Pi.single_apply, mul_ite] at he
    funext i
    rcases i with k|k <;> specialize he k <;>
      have h1 := hx (.inl k) <;> have h2 := hx (.inr k) <;>
      have h3 := hy (.inl k) <;> have h4 := hy (.inr k) <;>
      simp only [Pi.zero_apply] at h1 h2 h3 h4 <;>
      rcases hx' k with h5|h5 <;> rcases hy' k with h6|h6 <;> linarith


namespace Atlas
variable (T : Atlas d) (w : T.Label → ℤ)

def collapse (x : Option T.Label → ℝ) (i : T.Label) :=
  x (some i) + x none * (w i : ℝ)

def child (x : Option T.Label → ℝ) : Prop :=
  0 ≤ x ∧ T.valid (T.collapse w x) ∧ ∃ i, 0 < w i ∧ x (some i) = 0

def newRay : Option T.Label → Fin d → ℤ
  | some i => T.ray i
  | none => fun k => ∑ i, w i * T.ray i k

theorem value_collapse (x : Option T.Label → ℝ) :
    value (T.newRay w) x = value T.ray (T.collapse w x) := by
  funext k
  simp [value, Fintype.sum_option, newRay, collapse, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, add_comm]

theorem child_unique {x y : Option T.Label → ℝ}
    (hx : T.child w x) (hy : T.child w y) (h : T.collapse w x = T.collapse w y) :
    x = y := by
  have aux (a b) (ha : T.child w a) (hb : T.child w b)
      (he : T.collapse w a = T.collapse w b) : b none ≤ a none := by
    obtain ⟨i, hi, hz⟩ := ha.2.2
    have hh := congrFun he i
    simp only [collapse, hz, zero_add] at hh
    exact le_of_mul_le_mul_right (by rw [hh]; exact le_add_of_nonneg_left (hb.1 _))
      (show (0 : ℝ) < w i by exact_mod_cast hi)
  have h0 := le_antisymm (aux y x hy hx h.symm) (aux x y hx hy h)
  funext i
  cases i with
  | none => exact h0
  | some i => simpa [collapse, h0] using congrFun h i

theorem child_cover (hw : 0 ≤ w) (hp : ∃ i, 0 < w i) (z : Fin d → ℝ) :
    ∃ x, T.child w x ∧ value (T.newRay w) x = z := by
  obtain ⟨y, hy, rfl⟩ := T.cover z
  let S := Finset.univ.filter fun i => 0 < w i
  have hs : S.Nonempty := by obtain ⟨i,hi⟩ := hp; exact ⟨i, by simp [S,hi]⟩
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image S (fun i => y i / (w i : ℝ)) hs
  have hwr := (Finset.mem_filter.mp hr).2
  let a := y r / (w r : ℝ)
  let x : Option T.Label → ℝ := fun i => Option.elim i a (fun j => y j - a * w j)
  have he : T.collapse w x = y := by ext i; simp [collapse, x]
  refine ⟨x, ⟨?_, he.symm ▸ hy, r, hwr, ?_⟩, by rw [value_collapse, he]⟩
  · rintro (_|i)
    · exact div_nonneg (T.nn y hy r) (by exact_mod_cast hwr.le : (0 : ℝ) ≤ w r)
    · apply sub_nonneg.mpr
      rcases (show 0 ≤ w i from hw i).eq_or_lt with h|h
      · simpa [← h] using (show 0 ≤ y i from T.nn y hy i)
      · exact (le_div_iff₀ (by exact_mod_cast h : (0 : ℝ) < w i)).mp
          (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · change y r - y r / (w r : ℝ) * w r = 0
    rw [div_mul_cancel₀ _ (by exact_mod_cast hwr.ne'), sub_self]


theorem child_pure (hw : 0 ≤ w) (x) (hx : T.child w x) :
    ∃ S : Finset (Option T.Label), S.card = d ∧ Fits x S ∧
      ∀ y, 0 ≤ y → Fits y S → T.child w y := by
  obtain ⟨S, hs, hf, hv⟩ := T.pure _ hx.2.1
  have inside (i) (hi : i ∉ S) : x (some i) = 0 ∧ (x none = 0 ∨ w i = 0) := by
    have he : x (some i) + x none * (w i : ℝ) = 0 := by
      exact not_ne_iff.mp (fun h => hi (hf i h))
    have h1 : 0 ≤ x (some i) := hx.1 _
    have h2 : 0 ≤ x none * (w i : ℝ) :=
      mul_nonneg (hx.1 _) (by exact_mod_cast (show 0 ≤ w i from hw i))
    exact ⟨by linarith, by simpa using (show x none * (w i : ℝ) = 0 by linarith)⟩
  have ok (y : Option T.Label → ℝ) (hy : 0 ≤ y)
      (hout : ∀ i, i ∉ S → y (some i) = 0 ∧ (y none = 0 ∨ w i = 0)) :
      T.valid (T.collapse w y) := by
    apply hv
    · intro i
      exact add_nonneg (hy _) (mul_nonneg (hy _)
        (by exact_mod_cast (show 0 ≤ w i from hw i) : (0 : ℝ) ≤ w i))
    · intro i h
      by_contra hi
      obtain ⟨h0, h1|h1⟩ := hout i hi <;> simp [collapse, h0, h1] at h
  by_cases hall : ∀ i, 0 < w i → i ∈ S
  · obtain ⟨r, hr, hx0⟩ := hx.2.2
    have hrS := hall r hr
    refine ⟨insert none ((S.erase r).image some), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_erase_add_one hrS, hs]
    · rintro (_|i) hi
      · simp
      · have his : i ∈ S := by_contra fun hn => hi (inside i hn).1
        have hir : i ≠ r := by rintro rfl; contradiction
        simp [his, hir]
    · intro y hy hyf
      refine ⟨hy, ok y hy ?_, r, hr, ?_⟩
      · intro i hi
        refine ⟨?_, Or.inr (le_antisymm (le_of_not_gt fun h => hi (hall i h)) (hw i))⟩
        by_contra hn
        simpa [hi] using hyf (some i) hn
      · by_contra hn
        simpa using hyf (some r) hn
  · push Not at hall
    obtain ⟨r, hr, hrS⟩ := hall
    have hx0 := (inside r hrS).2.resolve_right hr.ne'
    refine ⟨S.image some, by rw [Finset.card_image_of_injective _ (Option.some_injective _), hs], ?_, ?_⟩
    · rintro (_|i) hi
      · contradiction
      · exact Finset.mem_image.mpr ⟨i, by_contra fun hn => hi (inside i hn).1, rfl⟩
    · intro y hy hyf
      have hn (i) (hi : i ∉ S) : y (some i) = 0 := by
        by_contra h
        simpa [hi] using hyf (some i) h
      have h0 : y none = 0 := by
        by_contra h
        simpa using hyf none h
      exact ⟨hy, ok y hy (fun i hi => ⟨hn i hi, Or.inl h0⟩), r, hr, hn r hrS⟩

def splitRay (hw : 0 ≤ w) (hp : ∃ i, 0 < w i) : Atlas d where
  Label := Option T.Label
  ray := T.newRay w
  valid := T.child w
  nn _ h := h.1
  pure := T.child_pure w hw
  cover := T.child_cover w hw hp
  unique := by
    intro x y hx hy h
    rw [value_collapse, value_collapse] at h
    exact T.child_unique w hx hy (T.unique _ _ hx.2.1 hy.2.1 h)


abbrev Form (n : ℕ) := (Fin n → ℤ) →ₗ[ℤ] ℤ

def Good (l : Form d) : Prop :=
  ∀ x, T.valid x → ∀ i j, 0 < x i → 0 < x j → 0 ≤ l (T.ray i) * l (T.ray j)

theorem new_eval (l : Form d) :
    l (T.newRay w none) = ∑ i, w i * l (T.ray i) := by
  have he : T.newRay w none = ∑ i, w i • T.ray i := by
    ext k
    simp [newRay, Finset.sum_apply]
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => l.map_smul (w i) (T.ray i)

theorem pos_old (hw : 0 ≤ w) {x} (hx : T.child w x) (i) (hi : 0 < x (some i)) :
    0 < T.collapse w x i :=
  add_pos_of_pos_of_nonneg hi (mul_nonneg (hx.1 _)
    (by exact_mod_cast (show 0 ≤ w i from hw i) : (0 : ℝ) ≤ w i))

theorem preserve (hw : 0 ≤ w) (hp : ∃ i, 0 < w i) (l : Form d) (h : T.Good l) :
    (T.splitRay w hw hp).Good l := by
  change ∀ x, T.child w x → ∀ i j, 0 < x i → 0 < x j →
    0 ≤ l (T.newRay w i) * l (T.newRay w j)
  intro x hx
  have aux (i) (hi : 0 < x (some i)) (hn : 0 < x none) :
      0 ≤ l (T.newRay w none) * l (T.ray i) := by
    rw [new_eval, Finset.sum_mul]
    apply Finset.sum_nonneg
    intro k _
    rcases (show 0 ≤ w k from hw k).eq_or_lt with hk|hk
    · simp [← hk]
    rw [mul_assoc]
    exact mul_nonneg hk.le (h _ hx.2.1 k i
      (add_pos_of_nonneg_of_pos (hx.1 _)
        (mul_pos hn (by exact_mod_cast hk : (0 : ℝ) < w k))) (T.pos_old w hw hx i hi))
  rintro (_|i) (_|j) hi hj
  · exact mul_self_nonneg _
  · exact aux j hj hi
  · rw [mul_comm]; exact aux i hi hj
  · exact h _ hx.2.1 i j (T.pos_old w hw hx i hi) (T.pos_old w hw hx j hj)

def bad (l : Form d) : Finset (T.Label × T.Label) :=
  Finset.univ.filter fun p => l (T.ray p.1) < 0 ∧ 0 < l (T.ray p.2) ∧
    ∃ x, T.valid x ∧ 0 < x p.1 ∧ 0 < x p.2

theorem mem_bad (l : Form d) (i j) : (i,j) ∈ T.bad l ↔
    l (T.ray i) < 0 ∧ 0 < l (T.ray j) ∧ ∃ x, T.valid x ∧ 0 < x i ∧ 0 < x j := by
  simp [bad]

theorem good_of_empty (l : Form d) (h : T.bad l = ∅) : T.Good l := by
  intro x hx i j hi hj
  by_contra! hn
  rcases mul_neg_iff.mp hn with ⟨a,b⟩|⟨a,b⟩
  · have := (T.mem_bad l j i).mpr ⟨b,a,x,hx,hj,hi⟩
    simp [h] at this
  · have := (T.mem_bad l i j).mpr ⟨a,b,x,hx,hi,hj⟩
    simp [h] at this


theorem decrease (l : Form d) (i j) (hij : (i,j) ∈ T.bad l) :
    ∃ U : Atlas d, (U.bad l).card < (T.bad l).card ∧ ∀ f, T.Good f → U.Good f := by
  obtain ⟨hi,hj,_⟩ := (T.mem_bad l i j).mp hij
  have hne : i ≠ j := by rintro rfl; omega
  let a := l (T.ray j)
  let b := -l (T.ray i)
  have ha : 0 < a := hj
  have hb : 0 < b := neg_pos.mpr hi
  let u : T.Label → ℤ := fun k => (if k = i then a else 0) + (if k = j then b else 0)
  have hu : 0 ≤ u := by intro k; simp only [u, Pi.zero_apply]; split_ifs <;> omega
  have hp : ∃ k, 0 < u k := ⟨i, by simp [u,hne,ha]⟩
  have hz : l (T.newRay u none) = 0 := by
    rw [new_eval]
    simp [u, add_mul, Finset.sum_add_distrib, ite_mul, a, b]
    ring
  let U := T.splitRay u hu hp
  refine ⟨U, ?_, T.preserve u hu hp⟩
  let E : T.Label × T.Label → U.Label × U.Label := fun p => (some p.1, some p.2)
  have sub : U.bad l ⊆ ((T.bad l).erase (i,j)).image E := by
    rintro ⟨p,q⟩ h
    obtain ⟨h1,h2,x,hx,hp',hq'⟩ := (U.mem_bad l p q).mp h
    change l (T.newRay u p) < 0 at h1
    change 0 < l (T.newRay u q) at h2
    change T.child u x at hx
    change Option T.Label at p q
    cases p with
    | none => exact False.elim (h1.ne hz)
    | some p =>
      cases q with
      | none => exact False.elim (h2.ne hz.symm)
      | some q =>
        refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
        · intro he
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨k,hk,hk0⟩ := hx.2.2
          have hk' : k = p ∨ k = q := by
            by_contra! hn
            simp [u, hn.1, hn.2] at hk
          rcases hk' with rfl|rfl
          · exact hp'.ne' hk0
          · exact hq'.ne' hk0
        · exact (T.mem_bad l p q).mpr ⟨h1,h2,_,hx.2.1,T.pos_old u hu hx p hp',
            T.pos_old u hu hx q hq'⟩
  exact lt_of_le_of_lt ((Finset.card_le_card sub).trans Finset.card_image_le)
    (Finset.card_erase_lt_of_mem hij)

theorem refine_one (T : Atlas d) (l : Form d) :
    ∃ U : Atlas d, U.Good l ∧ ∀ f, T.Good f → U.Good f := by
  by_cases h : T.bad l = ∅
  · exact ⟨T,T.good_of_empty l h,fun _ => id⟩
  obtain ⟨⟨i,j⟩,hij⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨U,hu,hkeep⟩ := T.decrease l i j hij
  obtain ⟨V,hv,hkeep'⟩ := U.refine_one l
  exact ⟨V,hv,fun f hf => hkeep' f (hkeep f hf)⟩
termination_by (T.bad l).card

theorem compatible_exists (S : Finset (Form d)) : ∃ U : Atlas d, ∀ f ∈ S, U.Good f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨axes d, by simp⟩
  | @insert f S _ ih =>
    obtain ⟨T,h⟩ := ih
    obtain ⟨U,hu,hk⟩ := T.refine_one f
    refine ⟨U, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hu
    · exact hk g (h g hg)


def Simplex (S : Finset T.Label) : Prop :=
  ∀ x, 0 ≤ x → Fits x S → T.valid x

def cone (S : Finset T.Label) : Set (Fin d → ℝ) :=
  {z | ∃ x, 0 ≤ x ∧ Fits x S ∧ value T.ray x = z}

theorem complete (z : Fin d → ℝ) :
    ∃ S : Finset T.Label, S.card = d ∧ T.Simplex S ∧ z ∈ T.cone S := by
  obtain ⟨x,hx,rfl⟩ := T.cover z
  obtain ⟨S,hs,hf,hv⟩ := T.pure x hx
  exact ⟨S,hs,hv,x,T.nn x hx,hf,rfl⟩

theorem sub_simplex {S R : Finset T.Label} (h : T.Simplex S) (hr : R ⊆ S) :
    T.Simplex R := fun x hx hf => h x hx fun i hi => hr (hf i hi)

theorem common_face {S R : Finset T.Label} (hs : T.Simplex S) (hr : T.Simplex R) :
    T.cone S ∩ T.cone R = T.cone (S ∩ R) := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,hxs,rfl⟩,⟨y,hy,hyr,he⟩⟩
    obtain rfl := T.unique y x (hr y hy hyr) (hs x hx hxs) he
    exact ⟨_,hy,fun i hi => Finset.mem_inter.mpr ⟨hxs i hi,hyr i hi⟩,rfl⟩
  · rintro ⟨x,hx,hf,rfl⟩
    exact ⟨⟨x,hx,fun i hi => (Finset.mem_inter.mp (hf i hi)).1,rfl⟩,
      ⟨x,hx,fun i hi => (Finset.mem_inter.mp (hf i hi)).2,rfl⟩⟩

/-- A real linear relation supported on a chart is trivial. -/
theorem independent {S : Finset T.Label} (h : T.Simplex S) {x}
    (hf : Fits x S) (hz : value T.ray x = 0) : x = 0 := by
  let p := fun i => max (x i) 0
  let n := fun i => max (-x i) 0
  have hp : T.valid p := h p (fun _ => le_max_right _ _) fun i hi =>
    hf i (by intro he; simp [p,he] at hi)
  have hn : T.valid n := h n (fun _ => le_max_right _ _) fun i hi =>
    hf i (by intro he; simp [n,he] at hi)
  have he : p = n := by
    apply T.unique _ _ hp hn
    funext k
    apply sub_eq_zero.mp
    rw [value, value, ← Finset.sum_sub_distrib]
    have hd (i) : p i - n i = x i := by unfold p n; grind
    simp_rw [← sub_mul, hd]
    exact congrFun hz k
  funext i
  have := congrFun he i
  simp only [p,n,Pi.zero_apply] at *
  grind

theorem compatible {S : Finset T.Label} (hs : T.Simplex S) {l} (hl : T.Good l)
    {i j} (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ l (T.ray i) * l (T.ray j) := by
  let x : T.Label → ℝ := fun k => if k ∈ S then 1 else 0
  have hx : T.valid x := hs x (by intro k; simp [x]; split <;> simp) (by simp [Fits, x])
  exact hl x hx i j (by simp [x,hi]) (by simp [x,hj])

/-- The common subcone satisfies the face condition on either side. -/
theorem face_of_sum {S R : Finset T.Label} (hs : T.Simplex S) (hr : T.Simplex R)
    {z u} (hz : z ∈ T.cone S) (hu : u ∈ T.cone S) (ha : z + u ∈ T.cone R) :
    z ∈ T.cone R := by
  obtain ⟨x,hx,hxs,rfl⟩ := hz
  obtain ⟨y,hy,hys,rfl⟩ := hu
  obtain ⟨a,ha,har,he⟩ := ha
  have hxy : Fits (x+y) S := by
    intro i hi
    by_contra h
    have h1 := not_ne_iff.mp (mt (hxs i) h)
    have h2 := not_ne_iff.mp (mt (hys i) h)
    simp [h1,h2] at hi
  have eq : a = x+y := by
    apply T.unique _ _ (hr a ha har) (hs _ (add_nonneg hx hy) hxy)
    rw [he]
    ext k
    simp [value, add_mul, Finset.sum_add_distrib]
  refine ⟨x,hx,fun i hi => har i ?_,rfl⟩
  rw [eq,Pi.add_apply]
  exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hx i) (Ne.symm hi)) (hy i)).ne'

end Atlas

def rowForm (B : Matrix (Fin m) (Fin d) ℤ) (i : Fin m) : Atlas.Form d :=
  (LinearMap.proj i).comp B.mulVecLin

structure Triangulated (A : Matrix (Fin s) (Fin m) ℤ) (n : ℕ) extends Lattice A n where
  charts : Atlas n
  signs : ∀ i, charts.Good (rowForm B i)

theorem triangulate (A : Matrix (Fin s) (Fin m) ℤ) :
    Nonempty (Triangulated A (m - (realMat A).rank)) := by
  obtain ⟨L⟩ := lattice_exists A
  obtain ⟨T,h⟩ := Atlas.compatible_exists (Finset.univ.image (rowForm L.B))
  exact ⟨⟨L,T,fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩

variable {M : Model s m} {b : RHS s}

def restricted (F : Face M b) : Matrix (Fin s) (Fin F.I.card) ℤ :=
  (Matrix.of fun i (j : ↥F.I) => M.A i j.val).reindex (Equiv.refl _) F.I.equivFin

theorem triangulate_face (F : Face M b) : Nonempty (Triangulated (restricted F) F.dim) := by
  have hr : (realMat (restricted F)).rank =
      (Matrix.of fun i (j : ↥F.I) => (M.A i j.val : ℝ)).rank :=
    by
      let D := Matrix.of fun i (j : ↥F.I) => (M.A i j.val : ℝ)
      have eq : realMat (restricted F) = D.reindex (Equiv.refl _) F.I.equivFin := by
        ext i j
        rfl
      rw [eq, Matrix.rank_reindex]
  simpa only [Face.dim, hr] using triangulate (restricted F)


theorem Triangulated.real_cover {A : Matrix (Fin s) (Fin m) ℤ}
    (P : Triangulated A d) (x : Fin m → ℝ) (hx : (realMat A).mulVec x = 0) :
    ∃ S : Finset P.charts.Label, S.card = d ∧ P.charts.Simplex S ∧
      ∃ z ∈ P.charts.cone S, (realMat P.B).mulVec z = x := by
  have hk : x ∈ LinearMap.ker (realMat A).mulVecLin := hx
  rw [← P.realRange] at hk
  obtain ⟨z,hz⟩ := hk
  obtain ⟨S,hs,hv,hc⟩ := P.charts.complete z
  exact ⟨S,hs,hv,z,hc,hz⟩

end
end EntropyFiber.Triangulation
