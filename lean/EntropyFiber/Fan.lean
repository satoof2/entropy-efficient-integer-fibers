module
public import EntropyFiber.Triangulation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Triangulation
open Matrix
open scoped Classical
noncomputable section
variable {d : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

theorem hole (A : Square d) (h : 1 < A.det.natAbs) :
    ∃ (c p : Fin d → ℤ) (N : ℤ), 0 < N ∧ (∀ i, 0 ≤ c i ∧ c i < N) ∧
      (∃ i, 0 < c i) ∧ p ≠ 0 ∧ A *ᵥ c = N • p := by
  have hn : ¬ Function.Surjective A.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  let N := |A.det|
  have hp : 0 < N := by apply abs_pos.mpr; omega
  have aux : ∃ v, A *ᵥ v = N • z := by
    rcases le_total 0 A.det with ha|ha
    · exact ⟨A.cramer z, by rw [mulVec_cramer]; simp [N,abs_of_nonneg ha]⟩
    · exact ⟨-A.cramer z, by rw [mulVec_neg, mulVec_cramer]; simp [N,abs_of_nonpos ha]⟩
  obtain ⟨v,hv⟩ := aux
  let q := fun i => v i / N
  let c := fun i => v i % N
  have hc (i) : 0 ≤ c i ∧ c i < N :=
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have he : A *ᵥ c = N • (z - A *ᵥ q) := by
    have hq : c = v - N • q := by
      ext i
      exact (eq_sub_iff_add_eq.mpr (Int.emod_add_mul_ediv (v i) N))
    rw [hq, mulVec_sub, mulVec_smul, hv, smul_sub]
  have hne : z - A *ᵥ q ≠ 0 := sub_ne_zero.mpr (hz q).symm
  refine ⟨c,_,N,hp,hc,?_,hne,he⟩
  by_contra! hn
  have hc0 : c = 0 := funext fun i => le_antisymm (hn i) (hc i).1
  rw [hc0, mulVec_zero] at he
  exact hne ((smul_eq_zero.mp he.symm).resolve_left hp.ne')

def Primitive (p : Fin d → ℤ) := ∀ a : ℤ, 0 < a → (∀ i, a ∣ p i) → a = 1

theorem primitive_part (p : Fin d → ℤ) (hp : p ≠ 0) :
    ∃ (a : ℤ) (v : Fin d → ℤ), 0 < a ∧ p = a • v ∧ Primitive v := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hp
  let S := (Finset.Icc 1 |p k|).filter fun a => ∀ i, a ∣ p i
  have mem (a : ℤ) (ha : 0 < a) (hd : ∀ i, a ∣ p i) : a ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, Int.le_of_dvd
      (abs_pos.mpr hk) (by rcases le_total 0 (p k) with h|h; rw [abs_of_nonneg h]; exact hd k; rw [abs_of_nonpos h]; exact dvd_neg.mpr (hd k))⟩,hd⟩
  have hs : S.Nonempty := ⟨1,mem 1 (by decide) (fun _ => one_dvd _)⟩
  let a := S.max' hs
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  have ha : 0 < a := (Finset.mem_Icc.mp hi).1
  choose v hv using hd
  refine ⟨a,v,ha,funext hv,?_⟩
  intro b hb hdiv
  have hab : a*b ≤ a := Finset.le_max' S _ (mem _ (mul_pos ha hb) fun i => by
    rw [hv i]; exact mul_dvd_mul_left a (hdiv i))
  have : b ≤ 1 := le_of_mul_le_mul_left (by simpa using hab : a*b ≤ a*1) ha
  omega

namespace Atlas
variable (T : Atlas d)

def mat (e : Fin d → T.Label) : Square d := Matrix.of fun i j => T.ray (e j) i
def support (e : Fin d → T.Label) := Finset.univ.image e
def Chart (e : Fin d → T.Label) := T.Simplex (T.support e)

theorem simplex_of_pos {x} (hx : T.valid x) (S : Finset T.Label)
    (hs : ∀ i ∈ S, 0 < x i) : T.Simplex S := by
  obtain ⟨R,_,hf,hr⟩ := T.pure x hx
  exact T.sub_simplex hr fun i hi => hf i (hs i hi).ne'

def indicator (S : Finset T.Label) (i : T.Label) : ℝ := if i ∈ S then 1 else 0

theorem valid_indicator {S} (h : T.Simplex S) : T.valid (T.indicator S) :=
  h _ (by intro i; simp [indicator]; split <;> simp) (by simp [Fits,indicator])


variable (a : T.Label → ℤ) (v : T.Label → Fin d → ℤ)
    (ha : ∀ i, 0 < a i) (hv : ∀ i, T.ray i = a i • v i)

theorem stable {x y} (hx : T.valid x) (hy : 0 ≤ y) (hs : ∀ i, x i = 0 → y i = 0) :
    T.valid y := by
  obtain ⟨S,_,hf,hh⟩ := T.pure _ hx
  exact hh y hy fun i hi => hf i (mt (hs i) hi)

include ha hv in
theorem scaled_value (x : T.Label → ℝ) :
    value T.ray (fun i => x i / (a i : ℝ)) = value v x := by
  funext k
  apply Finset.sum_congr rfl
  intro i _
  have h : (a i : ℝ) ≠ 0 := by exact_mod_cast (ha i).ne'
  rw [hv, Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← mul_assoc, div_mul_cancel₀ _ h]

def rescale (ha : ∀ i, 0 < a i) (hv : ∀ i, T.ray i = a i • v i) : Atlas d where
  Label := T.Label
  ray := v
  valid := T.valid
  nn := T.nn
  pure := T.pure
  cover := by
    intro z
    obtain ⟨x,hx,rfl⟩ := T.cover z
    refine ⟨fun i => x i * (a i : ℝ), T.stable hx ?_ ?_, ?_⟩
    · intro i
      exact mul_nonneg (T.nn x hx i) (by exact_mod_cast (ha i).le)
    · intro i hi; simp [hi]
    · rw [← T.scaled_value a v ha hv]
      congr 1
      funext i
      exact mul_div_cancel_right₀ _ (by exact_mod_cast (ha i).ne')
  unique := by
    intro x y hx hy he
    have aux (z) (hz : T.valid z) : T.valid (fun i => z i / (a i : ℝ)) :=
      T.stable hz (fun i => div_nonneg (T.nn _ hz i) (by exact_mod_cast (ha i).le))
        (by intro i hi; simp [hi])
    rw [← T.scaled_value a v ha hv, ← T.scaled_value a v ha hv y] at he
    funext i
    exact (div_left_inj₀ (by exact_mod_cast (ha i).ne' : (a i : ℝ) ≠ 0)).mp
      (congrFun (T.unique _ _ (aux x hx) (aux y hy) he) i)

theorem rescale_good (ha : ∀ i, 0 < a i) (hv : ∀ i, T.ray i = a i • v i)
    {l} (h : T.Good l) : (T.rescale a v ha hv).Good l := by
  intro x hx i j hi hj
  change 0 ≤ l (v i) * l (v j)
  have he := h x hx i j hi hj
  rw [hv i, hv j, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm] at he
  exact nonneg_of_mul_nonneg_right he (mul_pos (ha i) (ha j))

theorem injective_of_det {e} (he : (T.mat e).det ≠ 0) : Function.Injective e := by
  intro i j h
  by_contra hij
  exact he (Matrix.det_zero_of_column_eq hij (by intro k; simp [mat,h]))

theorem value_extend {e : Fin d → T.Label} (he : Function.Injective e) (x : Fin d → ℝ) :
    value T.ray (Function.extend e x 0) = (realMat (T.mat e)) *ᵥ x := by
  funext k
  unfold value
  rw [← Finset.sum_subset (Finset.subset_univ (T.support e)) (by
    intro i _ hi
    simp only [support, Finset.mem_image, Finset.mem_univ, true_and] at hi
    rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_mul])]
  unfold support
  rw [Finset.sum_image he.injOn]
  simp [Matrix.mulVec, dotProduct, realMat, mat, he.extend_apply, mul_comm]

theorem fits_extend (e : Fin d → T.Label) (x : Fin d → ℝ) :
    Fits (Function.extend e x 0) (T.support e) := by
  intro i hi
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and]
  by_contra h
  rw [Function.extend_apply' _ _ _ h] at hi
  exact hi rfl

theorem det_ne_zero {e} (hs : T.Chart e) (he : Function.Injective e) :
    (T.mat e).det ≠ 0 := by
  intro hz
  have hd : (realMat (T.mat e)).det = 0 := by
    rw [realMat, ← Int.cast_det, hz, Int.cast_zero]
  obtain ⟨x,hx,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [← T.value_extend he] at h0
  have hh := T.independent hs (T.fits_extend e x) h0
  exact hx (funext fun i => by simpa [he.extend_apply] using congrFun hh (e i))


theorem indicator_mem (e : Fin d → T.Label) (k) : 0 < T.indicator (T.support e) (e k) := by
  simp [indicator,support]

structure Cut where
  w : T.Label → ℤ
  N : ℤ
  p : Fin d → ℤ
  prim : Primitive p
  nn : 0 ≤ w
  pos : ∃ i, 0 < w i
  lt : ∀ i, w i < N
  eq : T.newRay w none = N • p

theorem cut_exists {e} (h : 1 < (T.mat e).det.natAbs) :
    ∃ C : T.Cut, ∀ i, 0 < C.w i → i ∈ T.support e := by
  have hi := T.injective_of_det (e := e) (by omega)
  obtain ⟨c,p,N,hN,hc,⟨j,hj⟩,hne,he⟩ := hole _ h
  obtain ⟨t,v,ht,hv,hprim⟩ := primitive_part _ hne
  let w := Function.extend e c (0 : T.Label → ℤ)
  have hw (i) (h : i ∉ T.support e) : w i = 0 := by
    simp only [support,Finset.mem_image,Finset.mem_univ,true_and] at h
    exact Function.extend_apply' (f := e) c (0 : T.Label → ℤ) i h
  have hb (i) : 0 ≤ w i ∧ w i < N*t := by
    have hnt : N ≤ N*t := le_mul_of_one_le_right hN.le ht
    by_cases hs : i ∈ T.support e
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
      rw [show w (e k) = c k from hi.extend_apply _ _ k]
      exact ⟨(hc k).1,(hc k).2.trans_le hnt⟩
    · rw [hw i hs]
      exact ⟨le_rfl,mul_pos hN ht⟩
  have eq : T.newRay w none = (N*t) • v := by
    rw [mul_smul, ← hv, ← he]
    funext k
    simp only [newRay]
    rw [← Finset.sum_subset (Finset.subset_univ (T.support e)) (by
      intro i _ hi'; rw [hw i hi', zero_mul])]
    unfold support
    rw [Finset.sum_image hi.injOn]
    simp [mulVec,dotProduct,w,hi.extend_apply,mat,mul_comm]
  refine ⟨⟨w,N*t,v,hprim,fun i => (hb i).1,
    ⟨e j, by simpa [w, hi.extend_apply] using hj⟩,fun i => (hb i).2,eq⟩,?_⟩
  exact fun i h => by_contra fun hn => h.ne' (hw i hn)

namespace Cut
variable {T} (C : T.Cut)

def rays : Option T.Label → Fin d → ℤ := fun i => Option.elim i C.p T.ray
def factor : Option T.Label → ℤ := fun i => Option.elim i C.N (fun _ => 1)

theorem positive : 0 < C.N := by
  obtain ⟨i,hi⟩ := C.pos
  exact hi.trans (C.lt i)

theorem factor_pos (i) : 0 < C.factor i := by
  cases i
  · exact C.positive
  · exact one_pos
theorem factor_eq (i : Option T.Label) : T.newRay C.w i = C.factor i • C.rays i := by
  cases i
  · exact C.eq
  · simp [rays,factor,newRay]

def refineAtlas : Atlas d :=
  (T.splitRay C.w C.nn C.pos).rescale C.factor C.rays C.factor_pos C.factor_eq

theorem good {l} (h : T.Good l) : C.refineAtlas.Good l :=
  (T.splitRay C.w C.nn C.pos).rescale_good C.factor C.rays C.factor_pos C.factor_eq
    (T.preserve C.w C.nn C.pos l h)

theorem smaller {e} (he : Function.Injective e) (hs : ∀ i, 0 < C.w i → i ∈ T.support e)
    (j : Fin d) (h : 0 < C.w (e j)) (hn : (T.mat e).det ≠ 0) :
    ((T.mat e).updateCol j C.p).det.natAbs < (T.mat e).det.natAbs := by
  have eq : C.N • C.p = fun k => ∑ i, C.w (e i) • T.mat e k i := by
    rw [← C.eq]
    funext k
    simp only [newRay]
    rw [← Finset.sum_subset (Finset.subset_univ (T.support e)) (by
      intro i _ hi
      have hi0 := le_antisymm (not_lt.mp (mt (hs i) hi)) (C.nn i)
      rw [hi0,zero_mul])]
    unfold support
    rw [Finset.sum_image he.injOn]
    rfl
  have hdet := (T.mat e).det_updateCol_sum j (C.w ∘ e)
  simp only [Function.comp_apply] at hdet
  rw [← eq, det_updateCol_smul, smul_eq_mul] at hdet
  have hab := congrArg Int.natAbs hdet
  rw [Int.natAbs_mul, Int.natAbs_mul] at hab
  have hlt : (C.w (e j)).natAbs < C.N.natAbs := by have := C.lt (e j); omega
  exact lt_of_mul_lt_mul_left (hab.trans_lt (Nat.mul_lt_mul_of_pos_right hlt
    (Int.natAbs_pos.mpr hn))) (Nat.zero_le _)


def lift (e : Fin d → T.Label) : Fin d → C.refineAtlas.Label := fun i => some (e i)

theorem old_chart (e : Fin d → T.Label) (h : C.refineAtlas.Chart (C.lift e)) :
    T.Chart e ∧ ∃ i, 0 < C.w i ∧ i ∉ T.support e := by
  let U := C.refineAtlas
  let x := U.indicator (U.support (C.lift e))
  have hx : T.child C.w x := U.valid_indicator h
  have hx1 (i) (hi : i ∈ T.support e) : 0 < x (some i) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (show (0 : ℝ) < U.indicator _ (C.lift e j) from by
      simp [indicator,support])
  obtain ⟨i,hi,h0⟩ := hx.2.2
  exact ⟨T.simplex_of_pos hx.2.1 _ (fun j hj => T.pos_old _ C.nn hx j (hx1 j hj)),
    i,hi,fun h => (hx1 i h).ne' h0⟩

theorem parent (f : Fin d → Option T.Label) (hf : C.refineAtlas.Chart f)
    (hin : (C.refineAtlas.mat f).det ≠ 0) (j) (hj : f j = none) :
    ∃ e, T.Chart e ∧ (C.refineAtlas.mat f).det.natAbs < (T.mat e).det.natAbs := by
  have fi : Function.Injective f := C.refineAtlas.injective_of_det hin
  let x : Option T.Label → ℝ := C.refineAtlas.indicator (C.refineAtlas.support f)
  have hx : T.child C.w x := C.refineAtlas.valid_indicator hf
  have hx1 (k) : 0 < x (f k) := C.refineAtlas.indicator_mem f k
  have hx0 : 0 < x none := hj ▸ hx1 j
  obtain ⟨R,hcard,hR,hS⟩ := T.pure _ hx.2.1
  have sub (i) (hi : 0 < C.w i) : i ∈ R :=
    hR i (add_pos_of_nonneg_of_pos (hx.1 _) (mul_pos hx0
      (by exact_mod_cast hi : (0 : ℝ) < C.w i))).ne'
  obtain ⟨r,hr,hr0⟩ := hx.2.2
  let e := fun k => (f k).getD r
  have ej : e j = r := by simp [e,hj]
  have fk (k) (h : k ≠ j) : f k = some (e k) := by
    unfold e
    cases he : f k with
    | none => exact False.elim (h (fi (he.trans hj.symm)))
    | some _ => rfl
  have en (k) (h : k ≠ j) : e k ≠ r := by
    intro he
    have := hx1 k
    rw [fk k h, he, hr0] at this
    exact lt_irrefl _ this
  have ei : Function.Injective e := by
    intro k l h
    by_cases hk : k = j
    · subst k
      by_contra hn
      exact en l (Ne.symm hn) (h.symm.trans ej)
    by_cases hl : l = j
    · subst l; exact False.elim (en k hk (h.trans ej))
    exact fi (by rw [fk k hk,fk l hl,h])
  have eqR : T.support e = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      by_cases hk : k = j
      · subst k; rw [ej]; exact sub r hr
      have hh := hx1 k
      rw [fk k hk] at hh
      exact hR _ (T.pos_old _ C.nn hx _ hh).ne'
    · rw [support,Finset.card_image_of_injective _ ei,Finset.card_univ,Fintype.card_fin,hcard]
  have hs : T.Chart e := by rw [Chart,eqR]; exact hS
  have hm : C.refineAtlas.mat f = (T.mat e).updateCol j C.p := by
    ext k l
    change C.rays (f l) k = _
    rw [Matrix.updateCol_apply]
    by_cases hl : l = j
    · subst l; simp [hj,rays]
    · simp [fk l hl,hl,rays,mat]
  refine ⟨e,hs,?_⟩
  rw [hm]
  exact C.smaller ei (by rw [eqR]; exact sub) j (ej.symm ▸ hr) (T.det_ne_zero hs ei)


end Cut

def Bound (M : ℕ) := ∀ e, T.Chart e → (T.mat e).det.natAbs ≤ M

def topCharts (M : ℕ) : Finset (Fin d → T.Label) :=
  Finset.univ.filter fun e => T.Chart e ∧ (T.mat e).det.natAbs = M

theorem mem_top {e M} : e ∈ T.topCharts M ↔ T.Chart e ∧ (T.mat e).det.natAbs = M := by
  simp [topCharts]

def Normal := ∀ i, T.ray i ≠ 0 → Primitive (T.ray i)

theorem normalize : ∃ U : Atlas d, U.Normal ∧ ∀ l, T.Good l → U.Good l := by
  have aux (i) : ∃ (t : ℤ) (v : Fin d → ℤ), 0 < t ∧ T.ray i = t • v ∧
      (v ≠ 0 → Primitive v) := by
    by_cases hi : T.ray i = 0
    · exact ⟨1,0,one_pos,by simp [hi]⟩
    obtain ⟨t,v,ht,hv,hp⟩ := primitive_part _ hi
    exact ⟨t,v,ht,hv,fun _ => hp⟩
  choose t v ht hv hp using aux
  exact ⟨T.rescale t v ht hv,hp,fun _ => T.rescale_good t v ht hv⟩

theorem reduce_top {M} (hm : 1 < M) (hb : T.Bound M) (hn : T.Normal)
    {e} (he : e ∈ T.topCharts M) :
    ∃ U : Atlas d, U.Bound M ∧ U.Normal ∧ (U.topCharts M).card < (T.topCharts M).card ∧
      ∀ l, T.Good l → U.Good l := by
  have hdet := (T.mem_top.mp he).2
  obtain ⟨C,hc⟩ := T.cut_exists (e := e) (by omega)
  let U := C.refineAtlas
  have aux (f : Fin d → Option T.Label) (hf : U.Chart f) :
      (U.mat f).det.natAbs < M ∨
        ∃ g, f = C.lift g ∧ T.Chart g ∧ g ≠ e := by
    by_cases h0 : (U.mat f).det = 0
    · left; rw [h0]; omega
    by_cases h : ∃ j, f j = none
    · obtain ⟨j,hj⟩ := h
      obtain ⟨g,hg,hlt⟩ := C.parent f hf h0 j hj
      exact Or.inl (hlt.trans_le (hb g hg))
    push Not at h
    have hsome (i) : (f i).isSome := Option.isSome_iff_ne_none.mpr (h i)
    let g := fun i => (f i).get (hsome i)
    have eq : f = C.lift g := funext fun i => (Option.some_get (hsome i)).symm
    have hh : U.Chart (C.lift g) := eq ▸ hf
    obtain ⟨hg,i,hi,his⟩ := C.old_chart g hh
    exact Or.inr ⟨g,eq,hg,fun heq => his (heq.symm ▸ hc i hi)⟩
  refine ⟨U,?_,?_,?_,fun _ => C.good⟩
  · intro f hf
    rcases aux f hf with h|⟨g,rfl,hg,_⟩
    · exact h.le
    · exact hb g hg
  · change ∀ i : Option T.Label, C.rays i ≠ 0 → Primitive (C.rays i)
    rintro (_|i) h
    · exact C.prim
    · exact hn i h
  · have sub : U.topCharts M ⊆ ((T.topCharts M).erase e).image C.lift := by
      intro f hf
      obtain ⟨h1,h2⟩ := U.mem_top.mp hf
      rcases aux f h1 with h|⟨g,rfl,hg,hn'⟩
      · exact False.elim (h.ne h2)
      · exact Finset.mem_image.mpr ⟨g, Finset.mem_erase.mpr
          ⟨hn',T.mem_top.mpr ⟨hg,h2⟩⟩,rfl⟩
    exact lt_of_le_of_lt ((Finset.card_le_card sub).trans Finset.card_image_le)
      (Finset.card_erase_lt_of_mem he)

theorem resolve (T : Atlas d) (M : ℕ) (hb : T.Bound M) (hn : T.Normal) :
    ∃ U : Atlas d, U.Bound 1 ∧ U.Normal ∧ ∀ l, T.Good l → U.Good l := by
  by_cases hm : 1 < M
  · by_cases ht : (T.topCharts M).Nonempty
    · obtain ⟨e,he⟩ := ht
      obtain ⟨U,hu,hun,hlt,hg⟩ := T.reduce_top hm hb hn he
      obtain ⟨V,hv,hvn,hg'⟩ := U.resolve M hu hun
      exact ⟨V,hv,hvn,fun l h => hg' l (hg l h)⟩
    · have hb' : T.Bound (M-1) := by
        intro e he
        have hne : (T.mat e).det.natAbs ≠ M := fun h => ht ⟨e,T.mem_top.mpr ⟨he,h⟩⟩
        have := hb e he
        omega
      exact T.resolve (M-1) hb' hn
  · exact ⟨T,fun e he => (hb e he).trans (not_lt.mp hm),hn,fun _ => id⟩
termination_by (M,(T.topCharts M).card)
decreasing_by all_goals decreasing_tactic

theorem smooth : ∃ U : Atlas d, U.Bound 1 ∧ U.Normal ∧ ∀ l, T.Good l → U.Good l := by
  obtain ⟨W,hw,hg⟩ := T.normalize
  let M := Finset.univ.sup fun e => (W.mat e).det.natAbs
  have hb : W.Bound M := fun e _ => Finset.le_sup (f := fun f => (W.mat f).det.natAbs)
    (Finset.mem_univ e)
  obtain ⟨U,hu,hun,hg'⟩ := W.resolve M hb hw
  exact ⟨U,hu,hun,fun l h => hg' l (hg l h)⟩


/-- One label per maximal simplex, without counting permutations. -/
abbrev MaxCone := {S : Finset T.Label // S.card = d ∧ T.Simplex S}

def order (S : T.MaxCone) : ↥S.val ≃ Fin d :=
  Fintype.equivFinOfCardEq (by simp [S.property.1])

def enum (S : T.MaxCone) (i : Fin d) : T.Label := ((T.order S).symm i).val

theorem enum_inj (S : T.MaxCone) : Function.Injective (T.enum S) :=
  Subtype.val_injective.comp (T.order S).symm.injective

theorem enum_support (S : T.MaxCone) : T.support (T.enum S) = S.val := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ((T.order S).symm j).property
  · intro hi
    exact Finset.mem_image.mpr ⟨T.order S ⟨i,hi⟩, Finset.mem_univ _, by simp [enum]⟩

def U (S : T.MaxCone) := T.mat (T.enum S)

theorem chart_enum (S : T.MaxCone) : T.Chart (T.enum S) := by
  rw [Chart,enum_support]
  exact S.property.2

theorem unimodular (h : T.Bound 1) (S : T.MaxCone) : IsUnit (T.U S).det := by
  have hn := T.det_ne_zero (T.chart_enum S) (T.enum_inj S)
  have hb := h _ (T.chart_enum S)
  rw [U,Int.isUnit_iff]
  omega

theorem integer_coords (h : T.Bound 1) (S : T.MaxCone) (z : Fin d → ℤ) :
    ∃! k, T.U S *ᵥ k = z := by
  have hu := T.unimodular h S
  obtain ⟨k,hk⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hu)) z
  exact ⟨k,hk,fun l hl => Matrix.mulVec_injective_of_det_ne_zero hu.ne_zero (hl.trans hk.symm)⟩

theorem coords_cast (S : T.MaxCone) (k : Fin d → ℤ) :
    value T.ray (Function.extend (T.enum S) (fun i => (k i : ℝ)) 0) =
      fun i => ((T.U S *ᵥ k) i : ℝ) := by
  rw [value_extend _ (T.enum_inj S)]
  funext i
  simp [realMat,U,mulVec,dotProduct]

theorem support_iff (S : T.MaxCone) (x : T.Label → ℝ) (R : Finset T.Label)
    (hx : Fits x S.val) : Fits x R ↔ ∀ i, x (T.enum S i) ≠ 0 → T.enum S i ∈ R := by
  constructor
  · exact fun h i => h _
  · intro h j hj
    have hm := hx j hj
    rw [← T.enum_support S] at hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact h i hj

theorem nonnegative_coords (h : T.Bound 1) (S : T.MaxCone) (z : Fin d → ℤ)
    (hz : (fun i => (z i : ℝ)) ∈ T.cone S.val) :
    ∃! k : Point d, T.U S *ᵥ (fun i => (k i : ℤ)) = z := by
  obtain ⟨k,hk,hu⟩ := T.integer_coords h S z
  obtain ⟨x,hx,hf,he⟩ := hz
  let y := Function.extend (T.enum S) (fun i => (k i : ℝ)) (0 : T.Label → ℝ)
  have hy : Fits y S.val := by rw [← T.enum_support S]; exact T.fits_extend _ _
  have heq : x = y := by
    apply sub_eq_zero.mp
    apply T.independent S.property.2
    · intro i hi
      by_contra hn
      simp [not_ne_iff.mp (mt (hf i) hn), not_ne_iff.mp (mt (hy i) hn)] at hi
    · have hy' : value T.ray y = value T.ray x := by
        unfold y; rw [T.coords_cast, hk, he]
      funext i
      simp [value,sub_mul,Finset.sum_sub_distrib] at hy' ⊢
      exact sub_eq_zero.mpr (congrFun hy'.symm i)
  have hnn (i) : 0 ≤ k i := by
    have hh : 0 ≤ x (T.enum S i) := hx _
    rw [heq] at hh
    simpa [y,(T.enum_inj S).extend_apply] using hh
  have hc : (fun i => ((k i).toNat : ℤ)) = k := funext fun i => Int.toNat_of_nonneg (hnn i)
  refine ⟨fun i => (k i).toNat, by dsimp only; rw [hc,hk], ?_⟩
  intro w hw
  have := hu _ hw
  funext i
  exact_mod_cast congrFun (this.trans hc.symm) i

theorem integer_cover (h : T.Bound 1) (z : Fin d → ℤ) :
    ∃ S : T.MaxCone, ∃ k : Point d, T.U S *ᵥ (fun i => (k i : ℤ)) = z := by
  obtain ⟨S,hs,hv,hz⟩ := T.complete (fun i => (z i : ℝ))
  exact ⟨⟨S,hs,hv⟩,(T.nonnegative_coords h ⟨S,hs,hv⟩ z hz).exists⟩


def point (S : T.MaxCone) (k : Point d) : Fin d → ℤ := T.U S *ᵥ (fun i => (k i : ℤ))

theorem membership (S R : T.MaxCone) (k : Point d) :
    (fun i => (T.point S k i : ℝ)) ∈ T.cone R.val ↔
      ∀ i, k i ≠ 0 → T.enum S i ∈ R.val := by
  let x := Function.extend (T.enum S) (fun i => (k i : ℝ)) (0 : T.Label → ℝ)
  have hf : Fits x S.val := by rw [← T.enum_support S]; exact T.fits_extend _ _
  have hv : value T.ray x = fun i => (T.point S k i : ℝ) := by
    simpa [point,x] using T.coords_cast S (fun i => (k i : ℤ))
  have hn : 0 ≤ x := by
    intro i
    change 0 ≤ x i
    by_cases hi : i ∈ S.val
    · rw [← T.enum_support S] at hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      simp [x,(T.enum_inj S).extend_apply]
    · exact (not_ne_iff.mp (mt (hf i) hi)).ge
  have he : Fits x R.val ↔ ∀ i, k i ≠ 0 → T.enum S i ∈ R.val := by
    rw [T.support_iff S _ _ hf]
    simp [x,(T.enum_inj S).extend_apply]
  rw [← he, ← hv]
  constructor
  · rintro ⟨y,hy,hr,hv'⟩
    exact (T.unique _ _ (R.property.2 y hy hr) (S.property.2 x hn hf) hv') ▸ hr
  · exact fun hr => ⟨x,hn,hr,rfl⟩

def multiplicity (z : Fin d → ℤ) :=
  (Finset.univ.filter (fun R : T.MaxCone => (fun i => (z i : ℝ)) ∈ T.cone R.val)).card

def patternCount (S : T.MaxCone) (P : Finset (Fin d)) :=
  (Finset.univ.filter (fun R : T.MaxCone => ∀ i ∈ P, T.enum S i ∈ R.val)).card

theorem multiplicity_pattern (S : T.MaxCone) (k : Point d) :
    T.multiplicity (T.point S k) =
      T.patternCount S (Finset.univ.filter fun i => k i ≠ 0) := by
  unfold multiplicity patternCount
  congr 1
  ext R
  simp [T.membership]

theorem multiplicity_origin : T.multiplicity 0 = Fintype.card T.MaxCone := by
  have h0 (R : T.MaxCone) : (fun _ => (0 : ℝ)) ∈ T.cone R.val :=
    ⟨0,le_rfl,by simp [Fits],by ext; simp [value]⟩
  simp [multiplicity,h0]

end Atlas


variable {s m : ℕ} {M : Model s m} {b : RHS s} (F : Face M b)

def active (j : Fin F.I.card) : Fin m := (F.I.equivFin.symm j).val

theorem active_inj : Function.Injective (active F) :=
  Subtype.val_injective.comp F.I.equivFin.symm.injective

theorem active_image : Finset.univ.image (active F) = F.I := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (F.I.equivFin.symm j).property
  · intro hi
    exact Finset.mem_image.mpr ⟨F.I.equivFin ⟨i,hi⟩,Finset.mem_univ _,by simp [active]⟩

theorem restricted_mul (g : Move m) (hg : ∀ i, i ∉ F.I → g i = 0) :
    (restricted F) *ᵥ (g ∘ active F) = M.A *ᵥ g := by
  ext i
  simp only [mulVec,dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ F.I)
    (show ∀ j ∈ (Finset.univ : Finset (Fin m)), j ∉ F.I → M.A i j * g j = 0 by
      intro j _ hj; rw [hg j hj,mul_zero])]
  have h := Finset.sum_image (f := fun j => M.A i j * g j)
    (s := Finset.univ) (active_inj F).injOn
  rw [active_image] at h
  exact h.symm

structure Resolved extends Lattice (restricted F) F.dim where
  atlas : Atlas F.dim
  bound : atlas.Bound 1
  signs : ∀ i, atlas.Good (rowForm B i)

theorem resolved_exists : Nonempty (Resolved F) := by
  obtain ⟨P⟩ := triangulate_face F
  obtain ⟨U,hu,_,hg⟩ := P.charts.smooth
  exact ⟨⟨P.toLattice,U,hu,fun i => hg _ (P.signs i)⟩⟩

namespace Resolved
variable {F} (P : Resolved F)

def move (z : Fin F.dim → ℤ) : Move m :=
  Function.extend (active F) (P.B *ᵥ z) 0

theorem move_active (z) (i) : P.move z (active F i) = (P.B *ᵥ z) i :=
  (active_inj F).extend_apply _ _ _

theorem move_off (z) (i) (hi : i ∉ F.I) : P.move z i = 0 := by
  rw [← active_image] at hi
  simp only [Finset.mem_image, Finset.mem_univ,true_and] at hi
  exact Function.extend_apply' _ _ _ hi

theorem move_kernel (z) : F.kernel (P.move z) := by
  refine ⟨?_,P.move_off z⟩
  rw [← restricted_mul F _ (P.move_off z)]
  have he : P.move z ∘ active F = P.B *ᵥ z := funext (P.move_active z)
  rw [he]
  have h : P.B *ᵥ z ∈ LinearMap.range P.B.mulVecLin := ⟨z,rfl⟩
  rw [P.integral] at h
  exact h

theorem move_inj : Function.Injective P.move := by
  intro x y h
  apply P.unique
  funext i
  rw [← P.move_active, ← P.move_active,h]

theorem move_surj (g) (hg : F.kernel g) : ∃ z, P.move z = g := by
  have hh : g ∘ active F ∈ LinearMap.ker (restricted F).mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,restricted_mul F _ hg.2,hg.1]
  rw [← P.integral] at hh
  obtain ⟨z,hz⟩ := hh
  refine ⟨z,?_⟩
  funext i
  by_cases hi : i ∈ F.I
  · rw [← active_image] at hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rw [P.move_active]
    exact congrFun hz j
  · rw [P.move_off _ _ hi,hg.2 _ hi]

def ray (S : P.atlas.MaxCone) (i : Fin F.dim) :=
  P.move (P.atlas.ray (P.atlas.enum S i))

theorem ray_sum (S : P.atlas.MaxCone) (z : Fin F.dim → ℤ) (i) :
    P.move (P.atlas.U S *ᵥ z) i = ∑ j, z j * P.ray S j i := by
  by_cases hi : i ∈ F.I
  · rw [← active_image] at hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    rw [move_active,mulVec_mulVec]
    simp only [ray,move_active,mulVec,dotProduct,Matrix.mul_apply,
      Atlas.U,Atlas.mat,of_apply]
    simp [mul_comm]
  · simp [ray,P.move_off _ _ hi]

theorem conformal (S : P.atlas.MaxCone) (j k i) : 0 ≤ P.ray S j i * P.ray S k i := by
  by_cases hi : i ∈ F.I
  · rw [← active_image] at hi
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
    rw [ray,ray,move_active,move_active]
    exact P.atlas.compatible (P.atlas.chart_enum S) (P.signs r)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · simp [ray,P.move_off _ _ hi]


def labels := Fintype.equivFin P.atlas.MaxCone

def fan : Fan F where
  count := Fintype.card P.atlas.MaxCone
  ray j := P.ray (P.labels.symm j)
  kernel _ _ := P.move_kernel _
  compatible j := P.conformal (P.labels.symm j)
  basis := by
    intro j g hg
    obtain ⟨z,rfl⟩ := P.move_surj g hg
    let S := P.labels.symm j
    obtain ⟨k,hk,hu⟩ := P.atlas.integer_coords P.bound S z
    refine ⟨k,fun i => ?_,?_⟩
    · exact (congrFun (congrArg P.move hk.symm) i).trans (P.ray_sum S k i)
    · intro w hw
      apply hu
      apply P.move_inj
      funext i
      exact (P.ray_sum S w i).trans (hw i).symm
  cover := by
    intro g hg
    obtain ⟨z,rfl⟩ := P.move_surj g hg
    obtain ⟨S,k,hk⟩ := P.atlas.integer_cover P.bound z
    refine ⟨P.labels S,k,fun i => ?_⟩
    rw [Equiv.symm_apply_apply]
    exact (congrFun (congrArg P.move hk.symm) i).trans (P.ray_sum S _ i)

end Resolved
end
end EntropyFiber.Triangulation

namespace EntropyFiber
open scoped Classical
noncomputable section
variable {s m : ℕ} {M : Model s m} {b : RHS s} {F : Face M b}

namespace Fan
variable (G : Fan F)

def displacement (j : Fin G.count) (k : Point F.dim) : Move m :=
  fun i => ∑ t, (k t : ℤ) * G.ray j t i

def contains (j : Fin G.count) (g : Move m) : Prop := ∃ k, G.displacement j k = g

def multiplicity (g : Move m) : ℕ := (Finset.univ.filter fun j => G.contains j g).card

def PatternRule : Prop :=
  ∀ j k k', (∀ i, k i = 0 ↔ k' i = 0) → ∀ h,
    G.contains h (G.displacement j k) ↔ G.contains h (G.displacement j k')

theorem origin : G.multiplicity 0 = G.count := by
  have h (j) : G.contains j 0 := ⟨0,by ext; simp [displacement]⟩
  simp [multiplicity,h]

theorem multiplicity_pos (g) (hg : F.kernel g) : 0 < G.multiplicity g := by
  obtain ⟨j,k,h⟩ := G.cover g hg
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,(funext h).symm⟩⟩

theorem multiplicity_pattern (hr : G.PatternRule) (j : Fin G.count) (k k' : Point F.dim)
    (h : ∀ i, k i = 0 ↔ k' i = 0) :
    G.multiplicity (G.displacement j k) = G.multiplicity (G.displacement j k') := by
  unfold multiplicity
  congr 1
  ext l
  simp [hr j k k' h l]

end Fan

namespace Triangulation.Resolved
variable (P : Resolved F)

theorem displacement_eq (j : Fin P.fan.count) (k : Point F.dim) :
    P.fan.displacement j k = P.move (P.atlas.point (P.labels.symm j) k) :=
  funext fun i => (P.ray_sum _ _ i).symm

theorem contains_iff (j : Fin P.fan.count) (z : Fin F.dim → ℤ) :
    P.fan.contains j (P.move z) ↔
      (fun i => (z i : ℝ)) ∈ P.atlas.cone (P.labels.symm j).val := by
  constructor
  · rintro ⟨k,hk⟩
    rw [displacement_eq] at hk
    obtain rfl := P.move_inj hk
    exact (P.atlas.membership _ _ k).mpr fun i _ =>
      ((P.atlas.order (P.labels.symm j)).symm i).property
  · intro hz
    obtain ⟨k,hk,_⟩ := P.atlas.nonnegative_coords P.bound (P.labels.symm j) z hz
    exact ⟨k,(P.displacement_eq j k).trans (congrArg P.move hk)⟩

theorem pattern : P.fan.PatternRule := by
  intro j k k' he h
  rw [displacement_eq,displacement_eq,contains_iff,contains_iff,
    Atlas.membership,Atlas.membership]
  simp only [Ne,he]

end Triangulation.Resolved

theorem fan_exists (F : Face M b) : ∃ G : Fan F, G.PatternRule := by
  obtain ⟨P⟩ := Triangulation.resolved_exists F
  exact ⟨P.fan,P.pattern⟩

end
end EntropyFiber

