module
public import EntropyFiber.Trial
public import EntropyFiber.Test.Envelope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace EntropyFiber.Test.Trials
open Trial MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- Two cells with total two around the mode (1,1), widths 64 on both labels. -/
def two : Widths (pairFan 2 two_pos) := Ray.widths (pairFan 2 two_pos) (one 2) ![1,1] 1

theorem two_mode : IsMode pair (one 2) (tot 2) ![1,1] :=
  pair_mode rfl (by intro i; fin_cases i <;> simp)

theorem two_dominates : two.Dominates (one 2) ![1,1] :=
  widths_dominate (fun j _ h => pairRay_le j h) two_mode

theorem two_total : two.total = 256 :=
  (pair_total two_pos rfl (by intro i; fin_cases i <;> simp)).2

/-- Z = 2 and W = 256: a trial accepts with probability 1/128. -/
theorem two_accept : law two (accept two (one 2) ![1,1]) = ENNReal.ofReal (1 / 128) := by
  rw [law_accept two_mode.1 two_dominates, pair_two.1, two_total]
  norm_num

/-- The shared face. Each of the two labels accepts the mode with probability 1/512, half of
its proposal probability 1/256; together they give 1/256. -/
theorem shared (j : Fin (pairFan 2 two_pos).count) :
    proposal two {(j, 0)} = 256⁻¹ ∧ threshold two (one 2) ![1,1] (j, 0) = 1 / 2 ∧
    law two {ω | outcome two (one 2) ![1,1] ω = some ![1,1]} = ENNReal.ofReal (1 / 256) := by
  have hb : two.block j 0 = 0 := by simp [Widths.block]
  have hd : (pairFan 2 two_pos).displacement j 0 = 0 := by ext; simp [Fan.displacement]
  refine ⟨?_, ?_, ?_⟩
  · rw [proposal_singleton, two_total, hb]
    simp
  · rw [threshold, copies]
    simp only [hb, hd, pair_two.2, Fan.rel_zero]
    norm_num
  · rw [law_some two_mode.1 two_dominates two_mode.1, two_total, div_self (q_pos _ _).ne']
    norm_num

/-- Given acceptance the mode has probability 1/2. -/
theorem conditional : cond (law two) (accept two (one 2) ![1,1])
    {ω | outcome two (one 2) ![1,1] ω = some ![1,1]} = ENNReal.ofReal (1 / 2) := by
  have hy := two_mode
  have h := pair_two.1
  rw [relMass_eq, div_eq_iff (q_pos _ _).ne'] at h
  have hp : pair.prob (one 2) (tot 2) ⟨_, hy.1⟩ ![1,1] = 1 / 2 := by
    refine (ite_eq_left hy.1).trans ?_
    rw [h, div_mul_cancel_right₀ (q_pos _ _).ne']
    norm_num
  rw [law_cond hy.1 two_dominates ⟨_, hy.1⟩, hp]

/-- A blocked direction. The tuple k = 1 keeps its proposal probability 1/256 and has
threshold zero, so it is proposed and always rejected. -/
theorem infeasible :
    let W := Ray.widths (pairFan 1 one_pos) (one 2) ![1,0] 1
    let p : Fin (pairFan 1 one_pos).count × Point (pairFace 1 one_pos).dim :=
      (first 1 one_pos, fun _ => 1)
    proposal W {p} = 256⁻¹ ∧ threshold W (one 2) ![1,0] p = 0 := by
  intro W p
  have ht := pair_total one_pos (y := ![1,0]) rfl (by intro i; fin_cases i <;> simp)
  have i₀ : Fin (pairFace 1 one_pos).dim := ⟨0, by rw [pair_dim]; exact one_pos⟩
  have sub : Subsingleton (Fin (pairFace 1 one_pos).dim) := by rw [pair_dim]; infer_instance
  have hn : W.n p.1 i₀ = 64 := by
    have := ht.1 p.1
    rwa [Widths.volume, Fintype.prod_subsingleton _ i₀] at this
  have hb : W.block p.1 p.2 = 0 := by
    rw [Widths.block, Fintype.sum_subsingleton _ i₀, hn]
    show 1 / 64 = 0
    norm_num
  constructor
  · rw [proposal_singleton, hb, ht.2]
    simp
  · have : (pairFan 1 one_pos).rel (one 2) ![1,0] p.1 p.2 = 0 :=
      pair_blocked _ fun h => by simpa [p] using congrFun h i₀
    simp [threshold, this]

end
end EntropyFiber.Test.Trials
