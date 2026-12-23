module
public import EntropyFiber.Prepare

namespace EntropyFiber.Test.Prepare
open Cmd EntropyFiber.Prepare WidthCost Function

-- The second point is discarded. The first has both a zero and a multibit count.
example :
    let b : RHS 1 := fun _ => 5
    let y : Point 2 := ![0,5]
    let l : List (Point 2) := [![1,4]]
    ∃ n, Runs (extract 1 2) (update (load b) 3 ((Code.point 2).list.enc (y::l))) n
      (fun i => if i = 0 then [false,false] else
        if i = 1 then [false,true,false,true] else []) := by
  intro b y l
  refine ⟨_, (extract_runs b y l).congr ?_⟩
  funext i
  rw [frame_ys]
  match i with
  | 0 | 1 => unfold y; decide
  | i+2 => simp

-- Copy V = 3 and scale the copy by 2² while keeping the original.
example :
    let σ : Store := update (fun _ => []) 0 (intBits 3)
    Runs (copy 0 4 5 ;; scaleLabel 4 2) σ 31
      (update σ 4 [false,false,false,true,true]) := by
  intro σ
  exact copyLabel_runs σ 0 4 5 2 3 (by decide) rfl rfl rfl (by decide) (by decide) (by decide)

#print axioms readCell_runs
#print axioms decode_runs
#print axioms extract_runs
#print axioms extract_soft
#print axioms fan_data_same
#print axioms compute_runs
#print axioms copyLabel_runs

#print axioms Source.save_runs
#print axioms relocate_runs
#print axioms plan_finite
#print axioms plan_read
#print axioms finish_exists
#print axioms for_support
#print axioms prepare_exists

open Sampler

-- The first three input registers are overwritten. For J = d = 1 the
-- label register is 34, saved at 36 and duplicated at 72 for K = 36.
example :
    let σ := frame [5,3,3]
    ∃ (P : Cmd) (k : ℕ) (τ : Store), Runs P σ k τ ∧ τ 0 = [] ∧ τ 1 = [true] ∧
      τ 36 = intBits 6 ∧ τ 72 = intBits 6 ∧ τ 100 = [] := by
  intro σ
  let f := plan 1 1 1 36 [1,2]
  obtain ⟨N,hN⟩ := plan_finite 1 1 1 36 [1,2]
  obtain ⟨P,_,hP⟩ := finish_exists skip f N 3 Budget.unit hN
  have hσ (i : ℕ) (hi : 3 ≤ i) : σ i = [] := frame_ge hi
  have hl (i : ℕ) : (σ i).length + 0 ≤ 4 := by
    match i with
    | 0 | 1 | 2 => unfold σ; decide
    | i+3 => rw [hσ _ (by omega)]; decide
  obtain ⟨k,_,p⟩ := hP σ σ 4 0 4 (by decide) (by simp) hl hσ Runs.skip
  refine ⟨P,k,_,p,?_⟩
  have low (i : ℕ) (hi : i < 38) :
      f i = if i = 0 then blank else if i = 1 then ⟨[true],none⟩
        else placePlan 1 1 1 [1,2] (i-2) := by
    dsimp only [f, plan]
    rw [extend_apply' _ _ _ (by rintro ⟨j,e⟩; unfold Restart.work at e; omega)]
  have high (i : ℕ) : f (i+38) = placePlan 1 1 1 [1,2] i :=
    by unfold f; rw [show i+38 = Restart.work 36 i by rfl, plan, (Restart.inj 36).extend_apply]
  have atWork (i : ℕ) : placePlan 1 1 1 [1,2] (6+2*(2*i)) =
      (if 2*i % 2 = 0 then rawPlan 1 1 [1,2] (2*i/2) else blank) :=
    by rw [show 6+2*(2*i) = Setup.work 1 1 (2*i) by rfl, placePlan, (Setup.work_inj 1 1).extend_apply]
  change (f 0).read σ = [] ∧ (f 1).read σ = [true] ∧ (f 36).read σ = intBits 6 ∧
    (f 72).read σ = intBits 6 ∧ (f 100).read σ = []
  rw [low 0 (by decide), low 1 (by decide), low 36 (by decide),
    show 72 = 34+38 by decide, high, show 100 = 62+38 by decide, high]
  simp only [show 36-2 = 34 by decide, show 34 = 6+2*(2*7) by decide,
    show 62 = 6+2*(2*14) by decide, atWork]
  unfold σ
  decide

end EntropyFiber.Test.Prepare
