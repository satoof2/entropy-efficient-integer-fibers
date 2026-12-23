module

public import EntropyFiber.Multiply.Unsigned
public import EntropyFiber.Multiply.Interface

@[expose] public section
namespace EntropyFiber.Multiply.Stack
open Cmd
open EntropyFiber.Code (wrap)

theorem asInt_mul (s t : Bool) (x y : ℕ) :
    asInt (xor s t) (x*y) = asInt s x * asInt t y := by
  cases s <;> cases t <;> simp [asInt]

def withSign (s t : Bool) := unsignedCmd ;; signOutput (xor s t)
def signedCmd := choose
  (chooseR (withSign false false) (withSign false true))
  (chooseR (withSign true false) (withSign true true))

theorem withSign_step (s t : Bool) (x y : Word) :
    Step (withSign s t) (wrap x, wrap y)
      (signed (asInt s (value x) * asInt t (value y)),[])
      (65000300*treeCost (x.length+y.length+2)+4) := by
  rw [← asInt_mul]
  exact (unsignedCmd_step x y).seq (signOutput_step _ _)

theorem signedCmd_step (x y : ℤ) :
    Step signedCmd (signed x,signed y) (signed (x*y),[])
      (65000300*treeCost (width (x,y))+8) := by
  let a := decide (x<0)
  let b := decide (y<0)
  let r := natBits x.natAbs
  let s := natBits y.natAbs
  have h := withSign_step a b r s
  have hx : asInt a (value r) = x := by
    unfold r
    rw [value_eq_machine,value_natBits]
    exact asInt_correct x
  have hy : asInt b (value s) = y := by
    unfold s
    rw [value_eq_machine,value_natBits]
    exact asInt_correct y
  have hw : r.length+s.length+2 = width (x,y) := by
    simp only [r,s,width,intBits,List.length_cons]
    omega
  rw [hx,hy,hw] at h
  let u := 65000300*treeCost (width (x,y))+4
  have g : Step (chooseR (withSign a false) (withSign a true))
      (wrap r,signed y) (signed (x*y),[]) (u+2) := by
    apply chooseR_step (t := u) b
    cases hb : b <;> rw [hb] at h <;> exact h
  apply choose_step (x := (wrap r,signed y)) (t := u+2) a
  cases ha : a <;> rw [ha] at g <;> exact g

end EntropyFiber.Multiply.Stack

namespace EntropyFiber.Multiply
open Cmd Stack

/-- The fixed two-input multiplier. Registers 1 and 2 hold sign-magnitude words.
The result is returned in register 0, with all scratch registers cleared. -/
def program := loadPair ;; signedCmd ;; unwrapSigned
def output (p : ℤ × ℤ) := bank (intBits (p.1*p.2),[])
def timeBound (n : ℕ) := 65000400*treeCost n
noncomputable def multiplyBudget := treeBudget.scale 65000400 (by norm_num)

theorem correct (p : ℤ × ℤ) : output p 0 = intBits (p.1*p.2) := rfl

theorem output_clear (p : ℤ × ℤ) (r : ℕ) (hr : r ≠ 0) : output p r = [] := by
  match r with
  | 0 => contradiction
  | 1 | 2 | _+3 => rfl

theorem width_pos (p : ℤ × ℤ) : 0 < width p := by
  simp only [width,intBits,List.length_cons]
  omega

theorem program_runs (x y : ℤ) :
    Runs program (input (x,y)) (timeBound (width (x,y))) (output (x,y)) := by
  apply ((loadPair_runs x y).seq
    ((signedCmd_step x y).closed.seq (unwrapSigned_runs (x*y)))).mono
  have h := transformWords_length x y
  rw [transformWords_correct] at h
  change (intBits (x*y)).length ≤ width (x,y) at h
  have := treeCost_ge (width (x,y))
  have := width_pos (x,y)
  unfold timeBound
  omega

theorem timeBound_soft (n : ℕ) (hn : 0 < n) :
    (timeBound n : ℝ) ≤ multiplyBudget.soft n := by
  rw [multiplyBudget,Budget.soft_scale,timeBound,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (treeCost_soft n hn) (by positivity)

/-- A direct bound at the actual signed input length, with no extra parameter. -/
theorem program_soft (x y : ℤ) :
    ∃ T : ℕ, (T : ℝ) ≤ multiplyBudget.soft (width (x,y)) ∧
      Runs program (input (x,y)) T (bank (intBits (x*y),[])) :=
  ⟨_,timeBound_soft _ (width_pos (x,y)),program_runs x y⟩

theorem affordable : Affordable program width (fun _ => 1) input output := by
  refine ⟨0,multiplyBudget,fun p => ⟨_,?_,program_runs p.1 p.2⟩⟩
  rw [pow_zero,one_mul]
  exact (timeBound_soft _ (width_pos p)).trans (Budget.soft_mono _ (Nat.le_succ _))

theorem affordable_rename {f : ℕ → ℕ} (hf : Function.Injective f) (κ : ℤ × ℤ → Store) :
    Affordable (program.rename f) width (fun _ => 1)
      (fun p => graft f (input p) (κ p)) (fun p => graft f (output p) (κ p)) :=
  affordable.rename hf κ

/-- A uniform program and budget, chosen before both signed operands. -/
theorem quasilinear :
    ∃ (c : Cmd) (B : Budget), ∀ x y : ℤ, ∃ T : ℕ,
      (T : ℝ) ≤ B.soft ((intBits x).length + (intBits y).length) ∧
      Runs c (input (x,y)) T (bank (intBits (x*y),[])) :=
  ⟨program, multiplyBudget, program_soft⟩

end EntropyFiber.Multiply
