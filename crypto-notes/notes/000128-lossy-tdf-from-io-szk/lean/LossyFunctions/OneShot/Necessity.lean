import LossyFunctions.OneShot.Statements
import LossyFunctions.OneShot.Quantum
import LossyFunctions.Cycle.Necessity

/-!
# A lossy function makes SZK hard for quantum circuits too

The problem is the same as in the classical case: to tell the two kinds of key apart. A quantum circuit that is right
two times in three would do so with an advantage of almost a third.
-/

noncomputable section
namespace LossyFunctions.QuantumModel
open Complexity Cryptography Filter Function Shared Shared.Quantum

variable {M : QuantumModel} {α : Type} [Coded α] {A : PromiseProblem α}

/-- An answer that is likely on every good input is likely overall, unless bad inputs are common. -/
theorem le_pr_bind {X : Type} (μ : Law X) {D : X → Law Bool} {good : X → Prop} {E : Bool → Prop}
    (h : ∀ x, good x → 2 / 3 ≤ (D x).pr E) : 2 / 3 ≤ (μ.bind D).pr E + μ.pr (¬ good ·) := by
  classical
  rw [Law.pr_bind, μ.pr_eq, ← Law.ex_add]
  refine μ.const_le_ex fun x => ?_
  by_cases hx : good x
  · simpa [hx] using h x hx
  · rw [ite_eq_left hx]
    linarith [(D x).pr_nonneg E]

/-- A problem is hard if a small circuit maps two indistinguishable distributions to yes-instances and to
no-instances. -/
theorem HardInWorstCase.of_indistinguishable {X : ℕ → Type} [∀ n, Bits (X n)] {μ ν : ∀ n, Law (X n)}
    (h : Polynomially fun n => M.Indist (μ n) (ν n)) {s : ℕ → ℕ} {f : ∀ n, X n → α} (hs : PolyBounded s)
    (short : ∀ n x, codeLength (f n x) ≤ s n) (hf : PolySize fun n x => input (s n) (f n x))
    (yes : Negligible fun n => (μ n).pr (f n · ∉ A.yes)) (no : Negligible fun n => (ν n).pr (f n · ∉ A.no)) :
    M.HardInWorstCase A := by
  -- Some circuit of size `S` solves all instances up to the size `s`, or beyond.
  let Solves (s S : ℕ) : Prop := ∃ t, s ≤ t ∧ t ≤ S ∧ ∃ D : Str t → Law Bool, M.Runs D S ∧ ∀ a, codeLength a ≤ t →
    2 / 3 ≤ (D (input t a)).pr fun answer => (a ∈ A.yes → answer = true) ∧ (a ∈ A.no → answer = false)
  suffices unsolved : ∀ c, ∀ᶠ n in atTop, ¬ Solves (s n) (n ^ c) by
    intro c
    have hard := hard_of_sizes (Solves := Solves) (fun ⟨t, low, high, D, runs, right⟩ le le' =>
      ⟨t, le.trans low, high.trans le', D, HasQCirc.mono runs le', right⟩) hs unsolved (c + 1)
    filter_upwards [eventually_gt_atTop 0, hard] with t pos hard D runs
    by_contra right
    exact hard ⟨t, le_rfl, Nat.le_self_pow c.succ_ne_zero t, D, HasQCirc.mono runs (Nat.pow_le_pow_right pos c.le_succ),
      fun a short => not_lt.1 fun wrong => right ⟨a, short, wrong⟩⟩
  intro c
  obtain ⟨gates, few, circuit⟩ := hf
  obtain ⟨d, total⟩ :=
    polyBounded_iff_eventually.1 (by fun_prop : PolyBounded fun n => 5 * n ^ c + 9 * gates n + 10)
  filter_upwards [h d, total, yes.abs_le_inv_pow 1, no.abs_le_inv_pow 1, eventually_ge_atTop 10]
    with n hidden total yes no large
  rintro ⟨t, low, high, D, runs, right⟩
  have code := ((isProj_resize (m := s n) (n := t)).comp_circ (circuit n)).congr fun x => (fit_input (short n x)).symm
  have close := abs_accept_sub_le (QIndist.mono hidden le_rfl (one_div_natCast_le (S := 10) (by decide) (by omega)))
    ((HasQCirc.comp M.universal runs code).mono (by simp; omega))
  have accepts := le_pr_bind (μ n) (good := (f n · ∈ A.yes)) (E := (· = true)) fun x mem =>
    (right _ ((short n x).trans low)).trans (Law.pr_mono _ fun _ h => h.1 mem)
  have rejects := le_pr_bind (ν n) (good := (f n · ∈ A.no)) (E := (¬ · = true)) fun x mem =>
    (right _ ((short n x).trans low)).trans (Law.pr_mono _ fun _ h => by simp [h.2 mem])
  have tenth : 1 / (n : ℝ) ^ 1 ≤ 1 / 10 := by simpa using one_div_natCast_le (by decide) large
  rw [Law.pr_not] at rejects
  push_cast at close
  linarith [(abs_le.1 close).2, (abs_le.1 yes).2, (abs_le.1 no).2]

theorem LossyFunctionExists.szkHard (h : M.LossyFunctionExists) : M.SZKHard :=
  let ⟨_, lossy, hidden⟩ := h
  let ⟨A, _, _, inSZK, hs, short, circuit, yes, no⟩ := lossy.exists_problem
  ⟨A, inSZK, .of_indistinguishable hidden hs short circuit yes no⟩

end LossyFunctions.QuantumModel
