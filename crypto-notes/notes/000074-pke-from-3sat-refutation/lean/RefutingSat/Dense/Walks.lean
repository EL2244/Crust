import RefutingSat.Dense.Walks.Drawing

/-!
# Walks that hide a coin, for nearly all variables (Sections 10.2 and 10.3)

A walk compresses a long equation to its two endpoints (`Absorbing`). The endpoints can remember the coin only through a
second solution, so we first add equations that leave only one.

* `FewSolutions`: the endpoints are short, so there are few solutions, and the very good ones form a linear space.
* `LongWalks`: equations from long walks exclude the others.
* `Isolation`: prescribed values then leave one solution, with noticeable probability (`added_isolates`).
* `Forgetting`: what the endpoints remember is a function of the state that the moves hardly change.
* `LinearityTest`, `Rigidity`: such a function splits into pieces whose signs are differences of solutions.
* `Hiding`: so nearly all variables have reliable walks (`Isolates.hasReliableWalks`).
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Filter

open Walks in
/-- One can choose walks at random so that, for every solvable system, they are reliable with noticeable probability. -/
theorem exists_walks (d : ℕ) : ∃ d', ∀ᶠ Λ : ℕ in atTop,
    ∀ {X I : Type} [Bits X] [Fintype I] {n N : ℕ} [NeZero n] (H : X → System (Fin n) I), Explicit N d H → Λ ≤ N →
      ∃ walks : Law (X → Fin n → Law (Walk (Fin n) I)),
        (∀ walk ∈ walks.support, ∀ p, Sampled (Cheap N d') (walk · p)) ∧
        ∀ Φ, (H Φ).Solvable Λ → 1 / Λ ^ 2 ≤ walks.pr fun walk => (H Φ).HasReliableWalks Λ (walk Φ) := by
  refine ⟨31 + (d + 9 + 17) + 2, (eventually_ge_atTop 100000000).mono fun Λ large X I _ _ n N _ H h small => ?_⟩
  -- Each list is at most a few times as long as `B`, or as its square.
  have square := sq_le_budget_succ N 30
  have sixteen := sixteen_le_budget N 30
  have power (k) (le : k ≤ 30) : Λ ^ k ≤ budget N 30 :=
    (pow_le_budget_add (le_budget (N := N) (d := 0) (by omega)) k).trans (budget_mono le_rfl (by omega))
  have big : N ≤ budget N 30 := le_budget (by omega)
  have slots := h.few_slots
  generalize budget N 30 = B at *
  have linear := Nat.mul_le_mul_left B sixteen
  have explicit (e) (le : d ≤ e) : Explicit (budget N 31) e H := explicit_mono h (le_budget (by omega)) le
  obtain ⟨setups, drawn, eq⟩ := sampled_added (Λ := Λ) (M := 8 * B) (explicit d le_rfl) (by linarith [power 30 le_rfl])
    (by omega)
  refine ⟨setups.map fun R Φ => Walks.walk (H Φ) Λ (R Φ), fun _ mem p => ?_, fun Φ ⟨quasi, x, solves⟩ => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := Law.mem_support_map.1 mem
    exact (sampled_walk (explicit _ (by omega)) (drawn R hR) (by omega) (by linarith [power 10 (by omega)])
      (by linarith) p).mono fun _ cheap => HasCirc.mono cheap (budget_le_budget le_rfl _)
  · refine (added_isolates quasi large solves).trans ?_
    rw [show added (H Φ) Λ = _ from eq Φ, Law.pr_map, Law.pr_map]
    exact setups.pr_mono fun R ⟨_, isolated⟩ => isolated.hasReliableWalks quasi large

end RefutingSat.Dense
