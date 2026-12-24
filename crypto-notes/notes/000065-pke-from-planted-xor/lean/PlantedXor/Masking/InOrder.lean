import PlantedXor.Masking.Procedures
import Shared.Cryptography.Approximate.Loops

/-! # Many runs of a masking procedure, each on an input that depends on the earlier runs -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Function

section
variable {J A B : Type} [DecidableEq J] {n : ℕ} (φ : J ≃ Fin n) (f : (J → A × B) → J → Law (A × B)) (blank : A × B)

/-- The results of the first `k` runs, in the order `φ`. Run `j` sees the results `ω` so far and draws from `f ω j`. -/
def firstRuns (k : ℕ) : Law (J → A × B) :=
  randomSteps (fun i ω => (f ω (φ.symm i)).map fun y => update ω (φ.symm i) y) (fun _ => blank) k

/-- If no run looks ahead, each result is a possible one in hindsight. -/
theorem firstRuns_consistent (causal : ∀ ω ω' j, (∀ i, φ i < φ j → ω i = ω' i) → f ω j = f ω' j) :
    ∀ k ≤ n, ∀ ω ∈ (firstRuns φ f blank k).support, ∀ j, (φ j).val < k → ω j ∈ (f ω j).support
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, le, ω', mem, j, lt => by
    rw [firstRuns, randomSteps_succ _ _ ⟨k, le⟩] at mem
    obtain ⟨ω, hω, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 mem
    have earlier {i} (h : (φ i).val < k) : update ω (φ.symm ⟨k, le⟩) y i = ω i :=
      update_of_ne (by rintro rfl; simp at h) _ _
    rw [causal _ ω j fun i h => earlier (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with h | h
    · rw [earlier h]
      exact firstRuns_consistent causal k (by omega) ω hω j h
    · obtain rfl : j = φ.symm ⟨k, le⟩ := φ.eq_symm_apply.2 (Fin.ext h)
      rwa [update_self]

variable [Finite J] (simulate : Law A)

/-- The public parts of the first `k` results in `ω`, followed by simulated ones. -/
def simulateRest (ω : J → A × B) (k : ℕ) : Law (J → A) :=
  Law.pi fun j => if (φ j).val < k then .pure (ω j).1 else simulate

theorem simulateRest_eq (ω : J → A × B) (i : Fin n) :
    simulateRest φ simulate ω i = (simulateRest φ simulate ω i).bind fun σ => simulate.map (update σ (φ.symm i)) := by
  unfold simulateRest
  rw [← Law.pi_update (A := fun _ : J => A)]
  refine congrArg Law.pi (funext fun j => ?_)
  by_cases h : j = φ.symm i <;> simp [h]

theorem simulateRest_update (ω : J → A × B) (i : Fin n) (y : A × B) :
    simulateRest φ simulate (update ω (φ.symm i) y) (i.val + 1) =
      (simulateRest φ simulate ω i).bind fun σ => .pure (update σ (φ.symm i) y.1) := by
  change _ = (simulateRest φ simulate ω i).bind fun σ => (Law.pure y.1).map (update σ (φ.symm i))
  unfold simulateRest
  rw [← Law.pi_update (A := fun _ : J => A)]
  refine congrArg Law.pi (funext fun j => ?_)
  by_cases h : j = φ.symm i
  · simp [h]
  · have ne : (φ j).val ≠ i := fun eq => h (φ.eq_symm_apply.2 (Fin.ext eq))
    simp only [update_of_ne h, show (φ j).val < i.val + 1 ↔ (φ j).val < i.val by omega]

end

variable {D : ℕ} {α : Type} [Setting D α] {P S P' S' X J : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (P' a)] [∀ a, Coded (S' a)] [∀ a, Coded (X a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  {R : ∀ a, P a → S a → P' a → S' a → Prop}

/-- **Runs in order.** Run a procedure once for each `j`, on a secret that is computed from `x` and from the results of the
runs of lower rank. -/
theorem Masking.inOrder (h : Masking R) (rank : ∀ a, J a → ℕ) (input : ∀ a, X a → (J a → P' a × S' a) → J a → S a)
    (causal : ∀ a x ω ω' j, (∀ i, rank a i < rank a j → ω i = ω' i) → input a x ω j = input a x ω' j)
    (blank : ∀ a, P' a × S' a) (hJ : Listed code J := by fast) (hrank : Fast rank := by fast)
    (hinput : Fast₃ input := by fast) (hblank : PTime code blank := by fast)
    (small : Bounded code fun a => P' a × S' a := by fast) :
    Masking fun a p (x : X a) (p' : J a → P' a) (s' : J a → S' a) =>
      ∀ j, R a p (input a x (fun i => (p' i, s' i)) j) (p' j) (s' j) := by
  classical
  obtain ⟨run, simulate, hrun, hsim, correct, hides⟩ := h
  obtain ⟨φ, hφ, -, mono⟩ := Listed.exists_equivFin_rank hJ hrank
  have hφ : PTime code φ := .equiv hφ
  obtain ⟨runs, eq, hruns⟩ : ∃ runs : ∀ a, P a → X a → ℕ → Law (J a → P' a × S' a),
      (runs = fun a p x k => firstRuns (φ a) (fun ω j => run a p (input a x ω j)) (blank a) k) ∧ Sampled₃ runs :=
    ⟨_, rfl, by fast⟩
  refine ⟨fun a p x => (runs a p x (Fintype.card (J a))).map fun ω => (fun j => (ω j).1, fun j => (ω j).2),
    fun a p => Law.pi fun _ => simulate a p, by fast, by fast, correct.mono fun a correct p x y mem j => ?_, ?_⟩
  · subst eq
    obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 mem
    exact correct _ _ _ (firstRuns_consistent (φ a) (fun ω j => run a p (input a x ω j)) _
      (fun ω ω' j same => congrArg _ (causal a x ω ω' j fun i lt => same i (mono a i j lt))) _ le_rfl ω hω j (φ a j).2)
  -- Hybrid number `k` has `k` real runs, and the others are simulated.
  refine (Hybrid.chain (n := fun a => Fintype.card (J a)) (fun a (x : P a × X a) k =>
    (runs a x.1 x.2 k).bind fun ω => simulateRest (φ a) (simulate a x.1) ω k) (by fast) ?_).symm.congr
    (fun a x => ?_) fun a x => ?_
  · refine hides.symm.reduce (fun a x => (runs a x.1.1 x.1.2 x.2.val).bind fun ω =>
        (simulateRest (φ a) (simulate a x.1.1) ω x.2.val).map fun σ => (ω, σ))
      (fun a x z => (x.1.1, input a x.1.2 z.1 ((φ a).symm x.2))) (fun a x z y => .pure (update z.2 ((φ a).symm x.2) y))
      (.of_forall fun a x => ?_) (.of_forall fun a x => ?_)
    · exact Law.bind_congr _ fun ω => simulateRest_eq (φ a) _ ω x.2
    · subst eq
      simp only [firstRuns, randomSteps_succ, Law.bind_bind, Law.map_bind, simulateRest_update]
      exact Law.bind_congr _ fun ω => Law.bind_comm _ _ _
  · simp only [simulateRest, Fin.is_lt, ite_true, Law.pi_pure]
    rfl
  · simp only [simulateRest, Nat.not_lt_zero, ite_false, Law.bind_const]

end PlantedXor
