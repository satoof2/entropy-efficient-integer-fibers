module
public import EntropyFiber.Sampler
public import EntropyFiber.WidthCost
public import EntropyFiber.Multiply.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Prepare
open Cmd WidthCost Multiply.Stack Function

variable {s m : ℕ}

def readCell (D r : ℕ) :=
  (iterate unwrapBody).rename (· + D) ;; drain (D+1) r ;; push r false

theorem high_bank (D : ℕ) (σ : Store) (h : ∀ i, D ≤ i → σ i = []) (x y : Word) :
    graft (· + D) (bank (x,y)) σ = update (update σ D x) (D+1) y := by
  funext i
  by_cases hi : D ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm D j, graft_apply (fun _ _ e => Nat.add_right_cancel e)]
    match j with
    | 0 | 1 => simp [Nat.add_comm]
    | j+2 => simp [bank, update_of_ne (show j+2+D ≠ D+1 by omega),
        h _ (by omega : D ≤ j+2+D)]; cases j <;> rfl
  · rw [update_of_ne (by omega : i ≠ D+1), update_of_ne (by omega : i ≠ D)]
    exact Function.extend_apply' _ _ _ (by rintro ⟨j,e⟩; change j+D = i at e; omega)

theorem readCell_runs (D r : ℕ) (hr : r < D) (σ : Store)
    (h : ∀ i, r ≤ i → σ i = []) (n : ℕ) (tail : Word) :
    Runs (readCell D r) (update σ D (Code.wrap (natBits n) ++ tail))
      (25*(natBits n).length+14) (update (update σ r (intBits n)) D tail) := by
  have a := ((unwrap_task (natBits n) []).run (tail,[])).rename
    (f := (· + D)) (fun _ _ e => Nat.add_right_cancel e) σ
  simp only [Multiply.Stack.join, List.append_nil, List.nil_append,
    high_bank D σ (fun i hi => h i (by omega))] at a
  have e : update (update σ D (Code.wrap (natBits n) ++ tail)) (D+1) [] =
      update σ D (Code.wrap (natBits n) ++ tail) := by
    rw [← update_eq_self (D+1) (update σ D (Code.wrap (natBits n) ++ tail))]; simp [h _ (by omega : r ≤ D+1)]
  rw [e] at a
  have b := drain_runs (by omega : D+1 ≠ r)
    (update (update σ D tail) (D+1) (natBits n).reverse)
  simp only [update_self, update_of_ne (by omega : r ≠ D+1), update_of_ne hr.ne,
    h r le_rfl, List.reverse_reverse, List.append_nil, List.length_reverse, update_idem] at b
  apply ((a.seq (b.seq Runs.push))).mono (by omega) |>.congr
  funext i
  by_cases hi : i = D+1
  · subst i; simp [h _ (by omega : r ≤ D+1), show D+1 ≠ r by omega]
  · by_cases ir : i = r
    · subst i; simp [intBits, update_of_ne hr.ne]
    · by_cases id : i = D <;> simp [id, update_of_ne ir, update_of_ne hi, update_of_ne (show D ≠ r by omega)]

def readPoint (D r : ℕ) : ℕ → Cmd
  | 0 => skip
  | m+1 => readCell D r ;; readPoint D (r+1) m

theorem readPoint_runs (D r : ℕ) (hd : r+m ≤ D) (σ : Store)
    (h : ∀ i, r ≤ i → σ i = []) (y : Point m) (tail : Word) :
    ∃ τ : Store, Runs (readPoint D r m) (update σ D (Code.pointBits m y ++ tail))
      (14*(Code.pointBits m y).length) (update τ D tail) ∧
      (∀ i, i < r → τ i = σ i) ∧ (∀ i : Fin m, τ (r+i.val) = intBits (y i)) ∧
      ∀ i, r+m ≤ i → τ i = [] := by
  induction m generalizing r σ with
  | zero => exact ⟨σ, Runs.skip, fun _ _ => rfl, fun i => Fin.elim0 i, h⟩
  | succ m ih =>
    let z : Point m := fun i => y i.succ
    have a := readCell_runs D r (by omega) σ h (y 0) (Code.pointBits m z ++ tail)
    obtain ⟨τ,b,lo,mid,hi⟩ := ih (r+1) (by omega) (update σ r (intBits (y 0)))
      (fun i e => by rw [update_of_ne (by omega : i ≠ r), h i (by omega)]) z
    refine ⟨τ, ?_, fun i e => (lo i (by omega)).trans (update_of_ne e.ne _ _),
      ?_, fun i e => hi i (by omega)⟩
    · rw [readPoint, Code.pointBits, List.append_assoc]
      apply (a.seq b).mono
      change _ ≤ 14*(Code.wrap (natBits (y 0)) ++ Code.pointBits m z).length
      rw [List.length_append, Code.length_wrap]; omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [lo r (by omega)]
      · rw [show r+j.succ.val = r+1+j.val by simp; omega]
        exact mid j

theorem decode_runs (D : ℕ) (hd : m ≤ D) (y : Point m) (tail : Word) :
    Runs (readPoint D 0 m ;; clear D)
      (update (fun _ => []) D (Code.pointBits m y ++ tail))
      (14*(Code.pointBits m y).length + (2*tail.length+1)) (frame (ys y)) := by
  obtain ⟨τ,a,_,mid,hi⟩ := readPoint_runs D 0 (by omega : 0+m ≤ D)
    (fun _ => []) (fun _ _ => rfl) y tail
  have b := clear_runs D (update τ D tail)
  rw [update_self, update_idem] at b
  apply (a.seq b).congr
  funext i
  rw [frame_ys]
  split_ifs with h
  · rw [update_of_ne (by omega : i ≠ D)]
    simpa using mid ⟨i,h⟩
  · by_cases e : i = D
    · subst i; simp
    · rw [update_of_ne e, hi i (by omega)]

def eraseBelow : ℕ → Cmd
  | 0 => skip
  | k+1 => eraseBelow k ;; clear k

theorem eraseBelow_runs (k L : ℕ) (σ : Store) (h : ∀ i, i < k → (σ i).length ≤ L) :
    Runs (eraseBelow k) σ (k*(2*L+1)) (fun i => if i < k then [] else σ i) := by
  induction k with
  | zero => simpa [eraseBelow] using (Runs.skip (σ := σ))
  | succ k ih =>
    have a := ih (fun i e => h i (by omega))
    have b := clear_runs k (fun i => if i < k then [] else σ i)
    simp only [lt_self_iff_false, ite_false] at b
    apply ((a.seq b).mono (by rw [Nat.succ_mul k]; have := h k (by omega); omega)).congr
    funext i
    by_cases e : i = k
    · subst i; simp
    · rw [update_of_ne e]; split_ifs <;> first | rfl | omega

def extract (s m : ℕ) :=
  let D := s+3+m
  pop (s+2) ;; move (s+2) D (D+1) ;; eraseBelow (s+1) ;; readPoint D 0 m ;; clear D

theorem extract_runs (b : RHS s) (y : Point m) (l : List (Point m)) :
    let xs := (Code.point m).list.enc (y::l)
    Runs (extract s m) (update (load b) (s+2) xs)
      (1 + ((8*xs.length+2) + ((s+1)*(2*inputLength b+1) + (14*xs.length+1))))
      (frame (ys y)) := by
  let D := s+3+m
  let tail := (Code.point m).list.enc l
  let u := Code.pointBits m y ++ tail
  have a := Runs.pop (σ := update (load b) (s+2) (true::u)) (r := s+2)
  rw [update_self, update_idem, List.tail_cons] at a
  have p := move_runs (by unfold D; omega : s+2 ≠ D) (by unfold D; omega : s+2 ≠ D+1)
    (by omega : D ≠ D+1) (update (load b) (s+2) u)
    (by rw [update_of_ne (by unfold D; omega : D+1 ≠ s+2), load_beyond _ (by unfold D; omega)])
  rw [update_self, update_idem, update_of_ne (by unfold D; omega : D ≠ s+2),
    load_beyond _ (by unfold D; omega), List.append_nil] at p
  have e : update (load b) (s+2) [] = load b := by
    exact (load_beyond b (by omega : s < s+2)) ▸ update_eq_self (s+2) (load b)
  rw [e] at p
  have c := eraseBelow_runs (s+1) (inputLength b) (update (load b) D u) (by
    intro i hi
    rw [update_of_ne (by unfold D; omega : i ≠ D)]
    cases i with
    | zero => simp
    | succ i =>
      rw [← length_load]
      exact Finset.single_le_sum (f := fun j : Fin s => (load b (j+1)).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,by omega⟩ : Fin s)))
  have q := decode_runs D (by unfold D; omega : m ≤ D) y tail
  have eq : (fun i => if i < s+1 then [] else update (load b) D u i) =
      update (fun _ => []) D u := by
    funext i
    by_cases hi : i = D
    · subst i; simp [show ¬ D < s+1 by unfold D; omega]
    · rw [update_of_ne hi, update_of_ne hi]
      split
      · rfl
      · exact load_beyond b (by omega)
  rw [eq] at c
  apply (a.seq (p.seq (c.seq q))).mono
  change _ ≤ 1 + ((8*(true::u).length+2) + ((s+1)*(2*inputLength b+1) + (14*(true::u).length+1)))
  simp only [u, List.length_cons, List.length_append]
  omega

def extractBudget (s : ℕ) (Bl : Budget) :=
  (Bl.scale 22 (by positivity)).join
    (Budget.unit.scale (3*(s:ℝ)+8) (by positivity))

variable {A : Model s m} {b : RHS s}

theorem extract_soft (A : Model s m) (Bl : Budget) (b : RHS s)
    (y : Point m) (l : List (Point m))
    (hl : (((Code.point m).list.enc (y::l)).length : ℝ) ≤ Bl.soft (inputLength b)) :
    ∃ n : ℕ, (n : ℝ) ≤ (extractBudget s Bl).soft (inputLength b) ∧
      Runs (extract s m) (update (load b) (s+2) ((Code.point m).list.enc (y::l))) n
        (frame (ys y)) := by
  refine ⟨_, ?_, extract_runs b y l⟩
  apply le_trans _ (Budget.soft_add_le _ _ _)
  rw [Budget.soft_scale, Budget.soft_scale, Budget.soft_unit]
  have h : (2 : ℝ) ≤ inputLength b := by exact_mod_cast A.two_le_inputLength b
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]

theorem fan_data_same (T : FanFamily A) {b' : RHS s}
    (F : Face A b) (F' : Face A b') (h : F.I = F'.I) :
    F.dim = F'.dim ∧ (T.fan F).count = (T.fan F').count ∧
    table (T.fan F) = table (T.fan F') := by
  rw [T.same F F' h]
  generalize T.fan F = G
  obtain ⟨I,e,a⟩ := F
  obtain ⟨I',e',a'⟩ := F'
  obtain rfl : I = I' := h
  exact ⟨rfl,rfl,rfl⟩

def compute (s : ℕ) (w : RatWeights m) (G d : ℕ) (tab : Table m) :=
  extract s m ;; widthProgram w G d tab

theorem compute_runs (s : ℕ) (w : RatWeights m) (G d : ℕ) (tab : Table m) (Bl : Budget) :
    ∃ B : Budget, ∃ C : ℕ, ∀ {A : Model s m} {b : RHS s} {F : Face A b}
      (fan : Fan F), table fan = tab → F.dim = d → ∀ (y : Point m) (l : List (Point m)),
      IsMode A w.toReal b y →
      (((Code.point m).list.enc (y::l)).length : ℝ) ≤ Bl.soft (inputLength b) →
      ∃ (n : ℕ) (out : List ℤ), (n : ℝ) ≤ B.soft (inputLength b) ∧
        Runs (compute s w G d tab) (update (load b) (s+2) ((Code.point m).list.enc (y::l))) n
          (frame (ys y ++ out)) ∧
        (widthOutputs w G d tab).map (get (ys y ++ out)) =
          widthVals fan w y G ++ List.ofFn (fun j => (volume fan w y G j : ℤ)) ++
            [((2 ^ d * ∑ j, volume fan w y G j : ℕ) : ℤ)] ∧
        ∀ x ∈ (widthOutputs w G d tab).map (get (ys y ++ out)), len x ≤ C * inputLength b := by
  obtain ⟨B,C,h⟩ := widths_compute w G d tab
  refine ⟨(extractBudget s Bl).join B,C,?_⟩
  intro A b F fan ht hd y l hy hl
  obtain ⟨n,hn,a⟩ := extract_soft A Bl b y l hl
  obtain ⟨k,out,hk,p,v,e⟩ := h fan ht hd y hy
  refine ⟨n+k,out,?_,a.seq p,v,e⟩
  rw [Nat.cast_add]
  exact (add_le_add hn hk).trans (Budget.soft_add_le _ _ _)

/-- A positive signed word already starts with a zero sign bit. Each extra
zero therefore doubles its magnitude and leaves a zero at the head. -/
theorem double_word {v : ℕ} (hv : 0 < v) :
    intBits ((2*v : ℕ) : ℤ) = false :: intBits (v : ℤ) := by
  have e : 2*v = Nat.bit false v := by simp [Nat.bit]
  have word (n : ℕ) (hn : 0 < n) : intBits (n : ℤ) = false :: n.bits := by
    simp [intBits, natBits, hn.ne', show ¬ (n : ℤ) < 0 by omega]
  rw [word _ (by omega), word v hv]
  rw [e, Nat.bits_append_bit _ _ (by intro h; omega)]

def scaleLabel (r : ℕ) : ℕ → Cmd
  | 0 => skip
  | d+1 => scaleLabel r d ;; push r false

theorem scaleLabel_runs (σ : Store) (r d v : ℕ) (hv : 0 < v)
    (h : σ r = intBits (v : ℤ)) :
    Runs (scaleLabel r d) σ d (update σ r (intBits ((2^d*v : ℕ) : ℤ))) := by
  induction d with
  | zero => simpa [scaleLabel, ← h] using (Runs.skip (σ := σ))
  | succ d ih =>
    apply (ih.seq Runs.push).congr
    rw [update_self, update_idem, pow_succ', Nat.mul_assoc, double_word (by positivity)]

theorem copyLabel_runs (σ : Store) (a r t d v : ℕ) (hv : 0 < v)
    (ha : σ a = intBits (v : ℤ)) (hr : σ r = []) (ht : σ t = [])
    (ar : a ≠ r) (at' : a ≠ t) (rt : r ≠ t) :
    Runs (copy a r t ;; scaleLabel r d) σ (9*(σ a).length+2+d)
      (update σ r (intBits ((2^d*v : ℕ) : ℤ))) := by
  have p := copy_runs ar at' rt σ ht
  rw [hr, List.append_nil] at p
  apply (p.seq (scaleLabel_runs _ r d v hv (by rw [update_self, ha]))).congr
  rw [update_idem]

end EntropyFiber.Prepare

namespace EntropyFiber.Prepare
open Cmd Function Multiply.Stack

/-- A literal prefix followed by an optional register from the original frame. -/
structure Source where
  bits : Word
  reg : Option ℕ

def Source.read (x : Source) (σ : Store) : Word :=
  x.bits ++ x.reg.elim [] σ

def writePrefix (r : ℕ) : Word → Cmd
  | [] => skip
  | b::bs => writePrefix r bs ;; push r b

theorem writePrefix_runs (σ : Store) (r : ℕ) (w : Word) :
    Runs (writePrefix r w) σ w.length (update σ r (w ++ σ r)) := by
  induction w with
  | nil => simpa [writePrefix] using (Runs.skip (σ := σ))
  | cons b bs ih =>
    apply (ih.seq Runs.push).congr
    rw [update_self, update_idem]; rfl

def Source.save (x : Source) (r t : ℕ) :=
  (x.reg.elim skip fun a => copy a r t) ;; writePrefix r x.bits

theorem Source.save_runs (x : Source) (σ ρ : Store) (D r t L : ℕ)
    (ha : x.reg.getD 0 < D) (hr : D ≤ r) (ht : r < t)
    (he : ρ r = []) (hf : ρ t = []) (eq : ∀ i, i < D → ρ i = σ i)
    (hl : ∀ i, (σ i).length ≤ L) :
    Runs (x.save r t) ρ (9*L+2+x.bits.length) (update ρ r (x.read σ)) ∧
    (x.read σ).length ≤ x.bits.length + L := by
  rcases x with ⟨w,_|a⟩
  · constructor
    · apply ((Runs.skip.seq (writePrefix_runs ρ r w)).mono (by simp)).congr
      rw [he]; rfl
    · simp [read]
  · change a < D at ha
    have p := copy_runs (by omega : a ≠ r) (by omega : a ≠ t) (by omega : r ≠ t) ρ hf
    rw [he, List.append_nil, eq a ha] at p
    constructor
    · apply ((p.seq (writePrefix_runs _ r w)).mono (by simp; have := hl a; omega)).congr
      rw [update_self, update_idem]; rfl
    · simpa [read] using hl a

def relocate (f : ℕ → Source) (D t : ℕ) : ℕ → Cmd
  | 0 => eraseBelow D
  | n+1 => (f n).save (D+n) t ;; relocate f D t n ;; move (D+n) n t

def result (f : ℕ → Source) (σ ρ : Store) (D n i : ℕ) :=
  if i < n then (f i).read σ else if i < D then [] else ρ i

theorem relocate_runs (f : ℕ → Source) (D t L H n : ℕ) (σ ρ : Store)
    (hn : n ≤ D) (ht : D+n ≤ t) (he : ρ t = [])
    (hf : ∀ i, i < n → (f i).reg.getD 0 < D ∧ (f i).bits.length ≤ H)
    (hl : ∀ i, (σ i).length ≤ L) (eq : ∀ i, i < D → ρ i = σ i)
    (hz : ∀ i, i < n → ρ (D+i) = []) :
    Runs (relocate f D t n) ρ (D*(2*L+1)+n*(17*L+9*H+4)) (result f σ ρ D n) := by
  induction n generalizing ρ with
  | zero =>
    unfold result; simpa [relocate] using eraseBelow_runs D L ρ
      (fun i hi => by rw [eq i hi]; exact hl i)
  | succ n ih =>
    have h := hf n (by omega)
    obtain ⟨p,len⟩ := (f n).save_runs σ ρ D (D+n) t L h.1 (by omega) (by omega)
      (hz n (by omega)) he eq hl
    let κ := update ρ (D+n) ((f n).read σ)
    have q := ih κ (by omega) (by omega)
      (by unfold κ; rw [update_of_ne (by omega : t ≠ D+n), he])
      (fun i hi => hf i (by omega))
      (fun i hi => by unfold κ; rw [update_of_ne (by omega : i ≠ D+n), eq i hi])
      (fun i hi => by unfold κ; rw [update_of_ne (by omega : D+i ≠ D+n), hz i (by omega)])
    let τ := result f σ κ D n
    have m := move_runs (by omega : D+n ≠ n) (by omega : D+n ≠ t)
      (by omega : n ≠ t) τ (by
        simp [τ, result, κ, show ¬ t < n by omega, show ¬ t < D by omega,
          update_of_ne (by omega : t ≠ D+n), he])
    have a : τ (D+n) = (f n).read σ := by
      simp [τ, result, κ, show ¬ D+n < n by omega]
    have b : τ n = [] := by simp [τ, result, show n < D by omega]
    rw [a,b,List.append_nil] at m
    apply ((p.seq (q.seq m)).mono (by rw [Nat.succ_mul n]; omega)).congr
    funext i
    by_cases e : i = n
    · subst i; simp [result]
    rw [update_of_ne e]
    by_cases j : i = D+n
    · subst i
      simp [result, show ¬ D+n < n+1 by omega, hz n (by omega)]
    rw [update_of_ne j]
    simp only [τ, result, κ, update_of_ne j, show (i < n+1) = (i < n) by apply propext; omega]


open Sampler
noncomputable section

def blank : Source := ⟨[],none⟩
def src (os : List ℕ) (i : ℕ) (d : ℕ := 0) : Source :=
  ⟨List.replicate d false, some (os.getD i 0)⟩

def rawPlan (J d : ℕ) (os : List ℕ) (r : ℕ) : Source :=
  if r < 3 then (if r = 1 then ⟨[true],none⟩ else blank)
  else if r < Choice.baseReg J then ⟨intBits (Choice.seed r),none⟩
  else if r-Choice.baseReg J < J then src os (J*d + (r-Choice.baseReg J)) d else blank

def placePlan (m J d : ℕ) (os : List ℕ) : ℕ → Source :=
  extend (Setup.work J d)
    (fun i => if i % 2 = 0 then rawPlan J d os (i/2) else blank)
    (extend (fun i : Fin m => Setup.cell J d i.val) (fun i => ⟨[],some i.val⟩)
      (extend Setup.address
        (fun p : Fin J × Fin d => src os (p.1.val*d+p.2.val)) (fun _ => blank)))

def plan (m J d K : ℕ) (os : List ℕ) : ℕ → Source :=
  let f := placePlan m J d os
  extend (Restart.work K) f (fun r =>
    if r = 0 then blank else if r = 1 then ⟨[true],none⟩ else f (r-2))

theorem plan_finite (m J d K : ℕ) (os : List ℕ) :
    ∃ N, ∀ r, N ≤ r → plan m J d K os r = blank := by
  let B := 2*(Choice.baseReg J + J)+m+1
  let M := Setup.base J d + 2*B
  have hp : ∀ r, M ≤ r → placePlan m J d os r = blank := by
    intro r hr
    unfold placePlan
    by_cases e : ∃ i, Setup.work J d i = r
    · obtain ⟨i,rfl⟩ := e
      rw [(Setup.work_inj J d).extend_apply]
      unfold Setup.work at hr
      unfold M B at hr
      have h : Choice.baseReg J + J ≤ i/2 := by omega
      have h3 : 3 ≤ Choice.baseReg J := by unfold Choice.baseReg; omega
      simp [rawPlan, show ¬ i/2 < 3 by omega, show ¬ i/2 < Choice.baseReg J by omega,
        show ¬ i/2 - Choice.baseReg J < J by omega]
    rw [extend_apply' _ _ _ e, extend_apply' _ _ _ ?_, extend_apply' _ _ _ ?_]
    · rintro ⟨⟨j,i⟩,rfl⟩
      have h := Nat.mul_le_mul_right d j.isLt
      rw [Nat.succ_mul] at h
      simp only [M, Setup.address, Setup.slot, Setup.base] at hr
      omega
    · rintro ⟨i,rfl⟩
      unfold M B Setup.cell Setup.work at hr
      omega
  refine ⟨M+(K+2), fun r hr => ?_⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show K+2 ≤ r by omega)
  have e : r = Restart.work K i := by unfold Restart.work; omega
  rw [e, plan, (Restart.inj K).extend_apply]
  exact hp i (by omega)

theorem read_extend {α : Type} (σ : Store) (f : α → ℕ) (x : α → Source) (y : ℕ → Source) :
    (fun i => (extend f x y i).read σ) =
      extend f (fun a => (x a).read σ) (fun i => (y i).read σ) := by
  classical
  funext i
  rw [extend_def, extend_def]
  split <;> rfl



open WidthCost
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}

theorem row_entry {J d : ℕ} (x : Fin J → Fin d → ℤ) (z : List ℤ) (j : Fin J) (i : Fin d) :
    ((List.ofFn fun k => List.ofFn (x k)).flatten ++ z)[j.val*d+i.val]? = some (x j i) := by
  induction J with
  | zero => exact Fin.elim0 j
  | succ J ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by simp)]
      simp
    · rw [List.getElem?_append_right (by simp only [List.length_ofFn, Fin.val_succ, Nat.succ_mul]; omega), List.length_ofFn, Fin.val_succ, Nat.succ_mul,
        show k.val*d+d+i.val-d = k.val*d+i.val by omega]
      exact ih (fun a => x a.succ) k

theorem src_read {vs : List ℤ} {os : List ℕ} {i v : ℕ} (d : ℕ) (hv : 0 < v)
    (e : (os.map (get vs))[i]? = some (v : ℤ)) :
    (src os i d).read (frame vs) = intBits ((2^d*v : ℕ) : ℤ) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.getElem_map] at he
  have h : os.getD i 0 = os[i]'(by simpa using hi) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]; rfl
  have lt : os.getD i 0 < vs.length := by
    rw [h]
    by_contra! hn
    simp [WidthCost.get, List.getElem?_eq_none hn] at he
    omega
  have ha : frame vs (os.getD i 0) = intBits (v : ℤ) := by rw [frame_lt lt,h,he]
  change List.replicate d false ++ frame vs (os.getD i 0) = _
  rw [ha]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, ih, pow_succ', Nat.mul_assoc,
      double_word (by positivity)]

theorem plan_read (W : Widths G) (y : Point m) (out : List ℤ) (K : ℕ) (os : List ℕ)
    (z : List ℤ)
    (ho : os.map (get (ys y ++ out)) =
      (List.ofFn fun j => List.ofFn fun i => (W.n j i : ℤ)).flatten ++
        List.ofFn (fun j => (W.volume j : ℤ)) ++ z) :
    let σ := Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))
    (fun r => (plan m G.count F.dim K os r).read (frame (ys y ++ out))) =
      Restart.layout K σ σ := by
  let ρ := frame (ys y ++ out)
  have hw (p : Fin G.count × Fin F.dim) :
      (src os (p.1.val*F.dim+p.2.val)).read ρ = intBits (W.n p.1 p.2) := by
    simpa using src_read (vs := ys y ++ out) (os := os) (i := p.1.val*F.dim+p.2.val)
      0 (W.n_pos p.1 p.2) (by rw [ho,List.append_assoc]; exact row_entry _ _ _ _)
  have hv (j : Fin G.count) :
      (src os (G.count*F.dim+j.val) F.dim).read ρ = intBits (labelW W j) := by
    apply src_read _ (W.volume_pos j)
    rw [ho,List.append_assoc,List.getElem?_append_right (by
      simp [List.length_flatten,List.map_ofFn,List.sum_ofFn])]
    simp only [List.length_flatten,List.map_ofFn,List.sum_ofFn,comp_apply,List.length_ofFn,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp)]
    simp
  have hy (i : Fin m) : ρ i = intBits (y i) := by
    have lo : i.val < (ys y).length := by rw [length_ys]; exact i.isLt
    unfold ρ
    rw [frame_lt (by rw [List.length_append]; omega),get_append lo,get_ys]
  have hr (r : ℕ) : (rawPlan G.count F.dim os r).read ρ = Choice.raw (labelW W) r := by
    unfold rawPlan Choice.raw
    split_ifs with a b c e <;> try rfl
    · simp [Source.read]
    · exact hv ⟨_,by assumption⟩
  have hp : (fun r => (placePlan m G.count F.dim os r).read ρ) =
      Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) := by
    unfold placePlan Setup.place graft Setup.context Setup.table
    rw [read_extend,read_extend,read_extend]
    simp only [hw]
    congr 1
    · funext i
      unfold paired
      split
      · exact hr _
      · simp [Choice.bank]; rfl
    · congr 1
      funext i
      exact hy i
  dsimp only [plan, Restart.layout, graft]
  rw [read_extend,hp]
  congr 1
  funext i
  unfold Restart.saved
  split_ifs <;> try rfl
  exact congrFun hp _


/-- The cost of copying and clearing also covers all the intermediate
registers left behind by the preceding computation. -/
theorem finish_exists (c : Cmd) (f : ℕ → Source) (N R : ℕ) (B : Budget)
    (hf : ∀ i, N ≤ i → f i = blank) :
    ∃ P : Cmd, ∃ D : Budget, ∀ (σ τ : Store) (L n x : ℕ),
      1 ≤ L → (L : ℝ) ≤ B.soft x →
      (∀ i, (σ i).length + n ≤ L) → (∀ i, R ≤ i → σ i = []) →
      Runs c σ n τ →
      ∃ k : ℕ, (k : ℝ) ≤ D.soft x ∧ Runs P σ k (fun i => (f i).read τ) := by
  let S := Finset.range N
  let a := fun i => (f i).reg.getD 0
  let b := fun i => (f i).bits.length
  let M := N + R + c.regs.sup id + S.sup a + 1
  let H := S.sup b
  let C := 1 + M*3 + N*(21+9*H)
  refine ⟨c ;; relocate f M (M+N) N, B.scale C (by unfold C; positivity), ?_⟩
  intro σ τ L n x hL hx hl hz hc
  have high (i : ℕ) (hi : M ≤ i) : τ i = [] := by
    obtain ⟨_,_,he⟩ := hc
    rw [he.frame i ?_, hz i (by unfold M at hi; omega)]
    intro mem
    have h : i ≤ c.regs.sup id := Finset.le_sup (f := id) mem
    unfold M at hi; omega
  have hM : N ≤ M := by unfold M; omega
  have p := relocate_runs f M (M+N) L H N τ τ hM le_rfl (high _ (by omega))
    (fun i hi => by
      have mem : i ∈ S := Finset.mem_range.mpr hi
      have ha : a i ≤ S.sup a := Finset.le_sup mem
      exact ⟨ha.trans_lt (by unfold M; omega), Finset.le_sup (f := b) mem⟩)
    (fun i => (hc.length_le i).trans (hl i)) (fun _ _ => rfl)
    (fun i _ => high _ (by omega))
  refine ⟨_, ?_, (hc.seq p).congr ?_⟩
  · have hn : n ≤ L := by have := hl 0; omega
    have h1 : 2*L+1 ≤ 3*L := by omega
    have h2 : 17*L+9*H+4 ≤ (21+9*H)*L := by
      rw [Nat.add_mul]
      have h := Nat.mul_le_mul_left (9*H) hL
      omega
    have le : n + (M*(2*L+1)+N*(17*L+9*H+4)) ≤ C*L := by
      unfold C
      conv_rhs => rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc M, Nat.mul_assoc N]
      have := Nat.mul_le_mul_left M h1
      have := Nat.mul_le_mul_left N h2
      omega
    rw [Budget.soft_scale]
    exact le_trans (by exact_mod_cast le : (_ : ℝ) ≤ (C : ℝ)*L)
      (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  · funext i
    unfold result
    split_ifs with h e
    · rfl
    · rw [hf i (by omega)]; rfl
    · rw [hf i (by omega), high i (by omega)]; rfl

theorem input_bounds (b : RHS s) (u : Word) :
    let σ := update (load b) (s+2) u
    (∀ i, (σ i).length ≤ inputLength b + u.length) ∧ (∀ i, s+3 ≤ i → σ i = []) := by
  constructor
  · intro i
    by_cases h : i = s+2
    · subst i; simp
    rw [update_of_ne h]
    by_cases hi : s < i
    · rw [load_beyond b hi]; simp
    cases i with
    | zero => simp
    | succ i =>
      apply le_trans _ (Nat.le_add_right _ _)
      rw [← length_load]
      exact Finset.single_le_sum (f := fun j : Fin s => (load b (j+1)).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,by omega⟩ : Fin s))
  · intro i hi
    rw [update_of_ne (by omega : i ≠ s+2), load_beyond b (by omega)]


def start (T : FanFamily A) (w : RatWeights m) (F : Face A b) (y : Point m) : Store :=
  let W := T.widths w.toReal F y
  let σ := Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))
  Restart.layout ((Link.trialCmd T w F).regs.sup id + 1) σ σ

theorem for_support (T : FanFamily A) (w : RatWeights m) (Bl : Budget) (I : Finset (Fin m)) :
    ∃ P : Cmd, ∃ B : Budget, ∀ {b : RHS s} (F : Face A b), F.I = I →
      ∀ {y : Point m} (l : List (Point m)), IsMode A w.toReal b y →
      (((Code.point m).list.enc (y::l)).length : ℝ) ≤ Bl.soft (inputLength b) →
      ∃ n : ℕ, (n : ℝ) ≤ B.soft (inputLength b) ∧
        Runs P (update (load b) (s+2) ((Code.point m).list.enc (y::l))) n (start T w F y) := by
  by_cases h : ∃ (b : RHS s) (F : Face A b), F.I = I
  case neg =>
    exact ⟨skip,Budget.unit,fun {b} F e => (h ⟨b,F,e⟩).elim⟩
  obtain ⟨b₀,F₀,rfl⟩ := h
  let tab := WidthCost.table (T.fan F₀)
  let d := F₀.dim
  let J := (T.fan F₀).count
  let os := widthOutputs w T.entry d tab
  let K := (Link.trialCmd T w F₀).regs.sup id + 1
  obtain ⟨N,hf⟩ := plan_finite m J d K os
  obtain ⟨B,_,hc⟩ := compute_runs s w T.entry d tab Bl
  obtain ⟨P,D,hp⟩ := finish_exists (compute s w T.entry d tab) (plan m J d K os)
    N (s+3) ((Budget.unit.join Bl).join B) hf
  refine ⟨P,D,?_⟩
  intro b F hi y l hy hl
  obtain ⟨hd,hj,ht⟩ := fan_data_same T F F₀ hi
  obtain ⟨n,out,hn,p,v,_⟩ := hc (T.fan F) ht hd y l hy hl
  let u := (Code.point m).list.enc (y::l)
  let L := inputLength b + u.length + n
  have hL : (L : ℝ) ≤ ((Budget.unit.join Bl).join B).soft (inputLength b) := by
    unfold L
    rw [Nat.cast_add,Nat.cast_add]
    apply le_trans _ (Budget.soft_add_le _ _ _)
    apply add_le_add _ hn
    apply le_trans _ (Budget.soft_add_le _ _ _)
    rw [Budget.soft_unit]
    exact add_le_add le_rfl hl
  obtain ⟨h1,h2⟩ := input_bounds b u
  obtain ⟨k,hk,q⟩ := hp _ _ L n (inputLength b)
    (by unfold L; have := A.two_le_inputLength b; omega) hL
    (fun i => Nat.add_le_add_right (h1 i) n) h2 p
  refine ⟨k,hk,q.congr ?_⟩
  have he := plan_read (T.widths w.toReal F y) y out K os
    [((2 ^ d * ∑ j, WidthCost.volume (T.fan F) w y T.entry j : ℕ) : ℤ)] v
  have hK : (Link.trialCmd T w F).regs.sup id + 1 = K := by
    rw [(Link.same_support T w F F₀ hi Budget.unit).1]
  unfold start
  rw [hK]
  rw [← show (T.fan F).count = J from hj, ← show F.dim = d from hd]
  exact he

theorem uniform_budget {ι : Type} (S : Finset ι) (B : ι → Budget) :
    ∃ D : Budget, ∀ i ∈ S, ∀ L, (B i).soft L ≤ D.soft L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Budget.unit, by simp⟩
  | insert i S _ ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨(B i).join D, fun j hj L => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Budget.soft_le_join_left _ _ _
    · exact (hD j hj L).trans (Budget.soft_le_join_right _ _ _)

/-- Ticket 35, deterministic preparation for the restart loop. -/
theorem prepare_exists (T : FanFamily A) (w : RatWeights m) (Bl : Budget) :
    ∃ (P : Finset (Fin m) → Cmd) (B : Budget),
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (l : List (Point m)),
        IsMode A w.toReal b y →
        ((((Code.point m).list.enc (y :: l)).length : ℕ) : ℝ) ≤ Bl.soft (inputLength b) →
        let W := T.widths w.toReal F y
        let σ := Sampler.Setup.place W y
          (Sampler.paired (Choice.raw (Sampler.labelW W)) (Choice.bank [] []))
        let K := (Sampler.Link.trialCmd T w F).regs.sup id + 1
        ∃ n : ℕ, (n : ℝ) ≤ B.soft (inputLength b) ∧
          Cmd.Runs (P F.I)
            (Function.update (load b) (s + 2) ((Code.point m).list.enc (y :: l))) n
            (Sampler.Restart.layout K σ σ) := by
  classical
  choose P B h using for_support T w Bl
  obtain ⟨D,hD⟩ := uniform_budget Finset.univ B
  refine ⟨P,D,?_⟩
  intro b F y l hy hl
  obtain ⟨n,hn,p⟩ := h F.I F rfl l hy hl
  exact ⟨n,hn.trans (hD F.I (Finset.mem_univ _) _),p⟩

end
end EntropyFiber.Prepare
