module
public import EntropyFiber.Contracts

@[expose] public section
namespace EntropyFiber.Test
variable {s m : ℕ} {A : Model s m} {w : RatWeights m} {machine : Machine s m}

theorem refined_implies_joint (h : TheoremD machine A w) : TheoremAB machine A w := by
  obtain ⟨p, B, hp⟩ := h (1 / 2) (by norm_num) (by norm_num)
  exact ⟨p, B, fun b => (hp b).1⟩

theorem empty_modes {b : RHS s} {ys : List (Point m)}
    (h : ∀ y, y ∈ ys ↔ IsMode A w.toReal b y) : ys = [] ↔ A.fiber b = ∅ := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨x, hx, hm⟩ := Finset.exists_max_image (A.fiber b) (q w.toReal)
      (Finset.nonempty_iff_ne_empty.mpr hn)
    have := (h x).mpr ⟨hx, hm⟩
    simp [he] at this
  · intro he
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    have := ((h y).mp hy).1
    simp [he] at this

end EntropyFiber.Test
