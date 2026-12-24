import SizeDepth.Statements
import SizeDepth.Formula
import SizeDepth.Formula.WriteOut
import Shared.LinearAlgebra.Logb

/-!
# Circuits of size t have depth about t^(3/4)

A circuit is a program whose steps have constant depth, so the formula of `Formula.lean` applies with `H = ⌈t^(1/4)⌉`.
-/

noncomputable section

namespace SizeDepth

open Complexity Expr

variable {ι : Type}

/-- A gate of `k` arguments as a formula, by case distinction on one argument after another. -/
def gateFormula : (k : ℕ) → ((Fin k → Bool) → Bool) → (Fin k → Expr Empty ι) → Expr Empty ι
  | 0, g, _ => const (g Fin.elim0)
  | k + 1, g, a =>
    a 0 * gateFormula k (fun y => g (Fin.cons true y)) (Fin.tail a) +
      (1 + a 0) * gateFormula k (fun y => g (Fin.cons false y)) (Fin.tail a)

theorem eval_gateFormula {k : ℕ} (g : (Fin k → Bool) → Bool) {a : Fin k → Expr Empty ι} {y : Fin k → Bool} {x : ι → F2}
    {γ : Empty → List Bool} (h : ∀ i, (a i).eval x γ = ofBit (y i)) : (gateFormula k g a).eval x γ = ofBit (g y) := by
  induction k with
  | zero => exact congrArg (fun y => ofBit (g y)) (Subsingleton.elim ..)
  | succ k ih =>
    simp only [gateFormula, eval_add, eval_mul, eval_one, h, ih _ (a := Fin.tail a) (y := Fin.tail y) fun i => h i.succ]
    conv_rhs => rw [← Fin.cons_self_tail y]
    cases y 0 <;> simp [show (1 + 1 : F2) = 0 from rfl]

theorem cost_gateFormula_le {k s : ℕ} (g : (Fin k → Bool) → Bool) {a : Fin k → Expr Empty ι} (h : ∀ i, (a i).cost s = 0) :
    (gateFormula k g a).cost s ≤ 3 * (s * k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have low (b) := ih (fun y => g (Fin.cons b y)) (a := Fin.tail a) fun i => h i.succ
    have := And.intro (low true) (low false)
    simp only [gateFormula, cost_add, cost_mul, cost_one, h, Nat.mul_add_one s]
    omega

/-- A wire as a leaf. -/
def wire {s : ℕ} : Source ι s → Expr Empty (ι ⊕ Binary ℕ)
  | .input i => var (.inl i)
  | .const b => const b
  | .gate j => var (.inr ⟨j⟩)

/-- A circuit as a program, with one step for each gate. -/
def program (C : Circuit ι Unit) : Program ι := fun n =>
  if lt : n < C.size then gateFormula _ (C.gate ⟨n, lt⟩).fn fun a => wire (C.arg _ a) else 0

theorem program_computes (C : Circuit ι Unit) (x : ι → Bool) :
    (program C).Computes x fun n => if lt : n < C.size then C.value x ⟨n, lt⟩ else false := by
  intro n γ
  rw [← ofBit_eq_one]
  refine Eq.congr_left ?_
  by_cases lt : n < C.size <;> simp only [program, lt, ↓reduceDIte]
  · rw [Circuit.value]
    refine eval_gateFormula _ fun a => ?_
    split <;> rename_i source eq <;> rw [eq]
    · rfl
    · rfl
    · have earlier : source.val < n := C.acyclic _ _ _ eq
      simp [wire, earlier]
  · rfl

theorem cost_program_le {C : Circuit ι Unit} (binary : C.Over .binary) (n s : ℕ) : (program C n).cost s ≤ s * 6 := by
  rw [program]
  split_ifs with lt
  · have := Nat.mul_le_mul_left s (binary ⟨n, lt⟩)
    exact (cost_gateFormula_le _ fun a => by cases C.arg _ a <;> rfl).trans (by omega)
  · exact Nat.zero_le _

/-- The main theorem in whole numbers: `H⁴` gates give depth `O(H³ log² H)`. -/
theorem exists_formula {f : (ι → Bool) → Bool} {t H d : ℕ} (h : InSize .binary f t) (pos : 0 < H) (size : t ≤ H ^ 4)
    (log : H ≤ 2 ^ d) (six : 6 ≤ d) : ∃ F : DeMorganFormula ι, F.eval = f ∧ F.depth ≤ 120000 * (H ^ 3 * (d + 1) ^ 2) := by
  obtain ⟨C, binary, small, eval⟩ := h
  obtain rfl : (fun x => C.eval x ()) = f := funext fun x => congrFun₂ eval x ()
  simp only [Circuit.eval]
  rcases C.out () with i | b | j
  · exact ⟨.lit i true, funext fun x => by simp [DeMorganFormula.eval], Nat.zero_le _⟩
  · exact ⟨.const b, rfl, Nat.zero_le _⟩
  have shallow (n s) : (program C n).cost s ≤ s * d := (cost_program_le binary n s).trans (Nat.mul_le_mul_left s six)
  obtain ⟨F, eval, depth⟩ := exists_deMorgan (a := (Shape.balanced H d pos log).recycled (program C) j) (f := (C.value · j))
    fun x => by simpa using recycled_decides pos log shallow (program_computes C x) (n := j) (by omega)
  have := cost_recycled_le pos log shallow j 1
  have : H * (d + 1) ≤ H ^ 3 * (d + 1) ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
  exact ⟨F, eval, by omega⟩

/-- **Theorem 1.1.** -/
theorem size_to_depth : SizeToDepth := by
  refine ⟨120000 * (2 ^ 3 * 9 ^ 2), fun n t f two h => ?_⟩
  have t_ge : (2 : ℝ) ≤ t := mod_cast two
  set root := (t : ℝ) ^ (1 / 4 : ℝ)
  have power (k : ℕ) : root ^ k = (t : ℝ) ^ (k / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  have fourth : root ^ 4 = t := by rw [power]; norm_num
  have one : 1 ≤ root := Real.one_le_rpow (by linarith) (by norm_num)
  have size : t ≤ ⌈root⌉₊ ^ 4 := by
    exact_mod_cast fourth.ge.trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil root) 4)
  have log : ⌈root⌉₊ ≤ 2 ^ (Nat.clog 2 t + 6) :=
    calc ⌈root⌉₊ ≤ t := Nat.ceil_le.2 ((le_self_pow₀ one (by decide)).trans fourth.le)
      _ ≤ _ := (Nat.le_pow_clog Nat.one_lt_two t).trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨F, eval, depth⟩ := exists_formula h (Nat.ceil_pos.2 (by linarith)) size log (by omega)
  have phases : (⌈root⌉₊ : ℝ) ≤ 2 * root := Nat.ceil_le_two_mul (by linarith)
  have bits : (Nat.clog 2 t + 6 + 1 : ℝ) ≤ 9 * Real.logb 2 t := by
    have : 1 ≤ Real.logb 2 t := (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by simpa using two)
    have clog := Real.clog_lt_logb_add_one t 2
    push_cast at clog
    linarith
  refine ⟨F, eval, ?_⟩
  calc (F.depth : ℝ) ≤ 120000 * (⌈root⌉₊ ^ 3 * (Nat.clog 2 t + 6 + 1) ^ 2) := mod_cast depth
    _ ≤ 120000 * ((2 * root) ^ 3 * (9 * Real.logb 2 t) ^ 2) := by gcongr
    _ = _ := by rw [mul_pow, power]; push_cast; ring

end SizeDepth
