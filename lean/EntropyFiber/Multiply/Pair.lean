module

public import EntropyFiber.Multiply.Base

@[expose] public section
namespace EntropyFiber.Multiply
open Cmd

theorem relabel {c : Cmd} {σ τ : Store} {T : ℕ}
    (e : Equiv.Perm ℕ) (h : Runs c σ T τ) :
    Runs (c.rename e) (σ ∘ e.symm) T (τ ∘ e.symm) := by
  have eq (s : Store) : graft e s σ = s ∘ e.symm := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [graft_apply e.injective, Function.comp_apply, Equiv.symm_apply_apply]
  simpa only [eq] using h.rename e.injective σ

/-- Inputs in 0 and 8, disposable copies in 6 and 7, counter in 9, widths in 3 and 5. -/
def duo (σ : Store) (x y a b k v w : List Bool) : Store :=
  incStore (widthStore (Function.update (Function.update σ 8 y) 9 k) a b v w) x [] []

namespace PairPrep

@[local simp] theorem get0 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 0 = x := rfl
@[local simp] theorem put0 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 0 z = duo σ z y a b k v w := by
  funext j
  by_cases h : j = 0
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get8 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 8 = y := rfl
@[local simp] theorem put8 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 8 z = duo σ x z a b k v w := by
  funext j
  by_cases h : j = 8
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get6 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 6 = a := rfl
@[local simp] theorem put6 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 6 z = duo σ x y z b k v w := by
  funext j
  by_cases h : j = 6
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get7 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 7 = b := rfl
@[local simp] theorem put7 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 7 z = duo σ x y a z k v w := by
  funext j
  by_cases h : j = 7
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get9 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 9 = k := rfl
@[local simp] theorem put9 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 9 z = duo σ x y a b z v w := by
  funext j
  by_cases h : j = 9
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get3 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 3 = v := rfl
@[local simp] theorem put3 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 3 z = duo σ x y a b k z w := by
  funext j
  by_cases h : j = 3
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get5 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 5 = w := rfl
@[local simp] theorem put5 (σ : Store) (x y a b k v w z : List Bool) :
    Function.update (duo σ x y a b k v w) 5 z = duo σ x y a b k v z := by
  funext j
  by_cases h : j = 5
  · subst j; rfl
  · simp [duo, widthStore, incStore, Function.update, h]

@[local simp] theorem get4 (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w 4 = σ 4 := rfl

def countMax : Cmd := loop 7 (pop 7 ;; pop 6 ;; push 9 false)

theorem countMax_runs (σ : Store) (x y a b k : List Bool) :
    Runs countMax (duo σ x y a b k [] []) (4*b.length+1)
      (duo σ x y (a.drop b.length) [] (List.replicate b.length false ++ k) [] []) := by
  induction b generalizing a k with
  | nil => simpa [countMax] using (Runs.done (σ := duo σ x y a [] k [] [])
      (r := 7) (c := pop 7 ;; pop 6 ;; push 9 false) rfl)
  | cons bit b ih =>
    have body := (Runs.pop (r := 7) (σ := duo σ x y a (bit::b) k [] [])).seq
      ((Runs.pop (r := 6)).seq (Runs.push (r := 9) (a := false)))
    simp at body
    refine (Runs.again (by simp) body (ih a.tail (false::k))).mono ?_ |>.congr ?_
    · simp only [List.length_cons]; omega
    · rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
      cases a <;> simp

def measurePair : Cmd := copy 0 6 4 ;; copy 8 7 4 ;; countMax ;; drain 9 6

theorem measurePair_runs (σ : Store) (ht : σ 4 = []) (x y : List Bool) :
    ∃ a : List Bool, a.length = max x.length y.length ∧
      Runs measurePair (duo σ x y [] [] [] [] []) (26 * max x.length y.length + 6)
        (duo σ x y a [] [] [] []) := by
  have l := copy_runs (a := 0) (b := 6) (t := 4) (by decide) (by decide) (by decide)
    (duo σ x y [] [] [] [] []) (by simp [ht])
  have r := copy_runs (a := 8) (b := 7) (t := 4) (by decide) (by decide) (by decide)
    (duo σ x y x [] [] [] []) (by simp [ht])
  have m := countMax_runs σ x y x y []
  have d := drain_runs (a := 9) (b := 6) (by decide)
    (duo σ x y (x.drop y.length) [] (List.replicate y.length false) [] [])
  simp at l r m d
  refine ⟨_, ?_, (l.seq (r.seq (m.seq d))).mono (by omega)⟩
  simp; omega

theorem swap_duo (σ : Store) (x y a b k v w : List Bool) :
    duo σ x y a b k v w ∘ (Equiv.swap 0 8).symm = duo σ y x a b k v w := by
  funext i
  by_cases h : i = 0
  · subst i; simp
  by_cases g : i = 8
  · subst i; simp
  simp [Equiv.swap_apply_of_ne_of_ne h g, duo, incStore, widthStore, Function.update, h, g]

def padLeft : Cmd := copy 3 5 4 ;; prepareBlocks
def padRight : Cmd := padLeft.rename (Equiv.swap 0 8)

theorem padLeft_runs (σ : Store) (ht : σ 4 = []) (x y v : List Bool)
    (n : ℕ) (hv : v.length = 2^blockLevel n) (hx : x.length ≤ n) :
    Runs padLeft (duo σ x y [] [] [] v []) (9*v.length+2+(88*(n+1)+3))
      (duo σ (packed v.length v.length x) y [] [] [] v []) := by
  have c := copy_runs (a := 3) (b := 5) (t := 4) (by decide) (by decide) (by decide)
    (duo σ x y [] [] [] v []) (by simp [ht])
  simp at c
  have p := prepareBlocks_level
    (widthStore (Function.update (Function.update σ 8 y) 9 []) [] [] v v)
    x n (by simp [hv]) (by simp [ht]) (by simp [hv]) hx
  rw [width_put5, ← hv] at p
  exact c.seq p

theorem padRight_runs (σ : Store) (ht : σ 4 = []) (x y v : List Bool)
    (n : ℕ) (hv : v.length = 2^blockLevel n) (hy : y.length ≤ n) :
    Runs padRight (duo σ x y [] [] [] v []) (9*v.length+2+(88*(n+1)+3))
      (duo σ x (packed v.length v.length y) [] [] [] v []) := by
  simpa only [swap_duo, padRight] using
    relabel (Equiv.swap 0 8) (padLeft_runs σ ht y x v n hv hy)

def prep : Cmd :=
  measurePair ;; push 3 false ;; loop 6 widthBody ;; padLeft ;; padRight

theorem prep_runs (σ : Store) (ht : σ 4 = []) (x y : List Bool) :
    ∃ v : List Bool, v.length = 2^blockLevel (max x.length y.length) ∧
      Runs prep (duo σ x y [] [] [] [] []) (350 * (max x.length y.length+1))
        (duo σ (packed v.length v.length x) (packed v.length v.length y) [] [] [] v []) := by
  obtain ⟨a, ha, ma⟩ := measurePair_runs σ ht x y
  have start := Runs.push (r := 3) (a := false) (σ := duo σ x y a [] [] [] [])
  simp at start
  obtain ⟨v,hv,run⟩ := widthLoop_runs
    (incStore (Function.update (Function.update σ 8 y) 9 []) x [] []) (by simpa [incStore] using ht)
    a [false]
  simp only [width_inc, List.length_cons, List.length_nil, ha, zero_add, mul_one] at hv run
  change Runs _ (duo σ x y a [] [] [false] []) _
    (duo σ x y [] [] [] v []) at run
  have l := padLeft_runs σ ht x y v _ hv (le_max_left _ _)
  have r := padRight_runs σ ht (packed v.length v.length x) y v _ hv (le_max_right _ _)
  refine ⟨v, hv, (ma.seq (start.seq (run.seq (l.seq r)))).mono ?_⟩
  have hc := blockLevel_capacity (max x.length y.length)
  rw [← hv] at hc
  have := Nat.le_mul_of_pos_left v.length (show 0 < v.length by rw [hv]; positivity)
  omega

theorem prep_affordable (σ : Store) (ht : σ 4 = []) :
    ∃ V : List Bool × List Bool → List Bool,
      (∀ p, (V p).length = 2^blockLevel (max p.1.length p.2.length)) ∧
      Affordable prep (fun p => max p.1.length p.2.length) (fun _ => 1)
        (fun p => duo σ p.1 p.2 [] [] [] [] [])
        (fun p => duo σ (packed (V p).length (V p).length p.1)
          (packed (V p).length (V p).length p.2) [] [] [] (V p) []) := by
  choose V hv hr using (fun p : List Bool × List Bool => prep_runs σ ht p.1 p.2)
  refine ⟨V, hv, 0, Budget.unit.scale 350 (by norm_num), fun p => ⟨_, ?_, hr p⟩⟩
  simp [Budget.soft_scale]

end PairPrep
end EntropyFiber.Multiply
