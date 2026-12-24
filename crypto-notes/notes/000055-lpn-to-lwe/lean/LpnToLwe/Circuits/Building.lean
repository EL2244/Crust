import LpnToLwe.Circuits.Checked

/-!
# Building a circuit within a budget

`P.Builds V n Goal` says that gates of total price `n` can be appended to the forms `V` so that `Goal` holds from then
on. The goal is typically that some function is known.
-/

noncomputable section
namespace LpnToLwe
open Finset

/-- Which lists of gates may be used, and at what price. -/
structure Pricing (Y : Type) where
  Costs : List (Gate Y) → ℕ → Prop
  nil : Costs [] 0
  append {gs gs' m n} : Costs gs m → Costs gs' n → Costs (gs ++ gs') (m + n)

variable {R Y ι : Type} [CommRing R]

namespace Pricing

/-- Each gate has `h` checks and order `j`, and costs 1. -/
def fitting (h j : ℕ) : Pricing Y where
  Costs gs n := gs.length = n ∧ ∀ g ∈ gs, g.Fits h j
  nil := by simp
  append h h' := ⟨by simp [h.1, h'.1], List.forall_mem_append.2 ⟨h.2, h'.2⟩⟩

/-- The same prices, for balanced sets of gates only. -/
def balanced (P : Pricing Y) : Pricing Y where
  Costs gs n := P.Costs gs n ∧ Balanced gs
  nil := ⟨P.nil, fun _ _ => rfl⟩
  append h h' := ⟨P.append h.1 h'.1, h.2.append h'.2⟩

/-- A circuit of price at most `n` on top of `V` achieves the goal, whatever is appended later. -/
def Builds (P : Pricing Y) (V : Submodule R (Y → R)) (n : ℕ) (Goal : Submodule R (Y → R) → Prop) : Prop :=
  ∃ gs, ∃ m ≤ n, IsCircuit ∅ V gs ∧ P.Costs gs m ∧ ∀ V' ≥ extend V gs, Goal V'

namespace Builds
variable {P : Pricing Y} {V V₁ : Submodule R (Y → R)} {m n : ℕ} {A B : Submodule R (Y → R) → Prop}

theorem done (h : ∀ V' ≥ V, A V') : P.Builds V n A := ⟨[], 0, n.zero_le, trivial, P.nil, by simpa using h⟩

theorem le (h : P.Builds V m A) (hmn : m ≤ n) : P.Builds V n A :=
  let ⟨gs, k, hk, rest⟩ := h
  ⟨gs, k, hk.trans hmn, rest⟩

theorem imp (h : P.Builds V n A) (hAB : ∀ V' ≥ V, A V' → B V') : P.Builds V n B :=
  let ⟨gs, k, hk, circuit, cost, goal⟩ := h
  ⟨gs, k, hk, circuit, cost, fun V' le => hAB V' (le_extend.trans le) (goal V' le)⟩

theorem start_le (h : P.Builds V n A) (hV : V ≤ V₁) : P.Builds V₁ n A :=
  let ⟨gs, k, hk, circuit, cost, goal⟩ := h
  ⟨gs, k, hk, circuit.mono subset_rfl hV, cost, fun V' le => goal V' ((extend_mono hV).trans le)⟩

/-- One circuit after another. -/
theorem andThen (h : P.Builds V m A) (h' : ∀ V' ≥ V, A V' → P.Builds V' n B) : P.Builds V (m + n) B := by
  obtain ⟨gs, k, hk, circuit, cost, goal⟩ := h
  obtain ⟨gs', k', hk', circuit', cost', goal'⟩ := h' _ le_extend (goal _ le_rfl)
  exact ⟨gs ++ gs', k + k', by omega, isCircuit_append.2 ⟨circuit, circuit'⟩, P.append cost cost',
    by rwa [extend_append]⟩

theorem and (h : P.Builds V m A) (h' : P.Builds V n B) : P.Builds V (m + n) fun V' => A V' ∧ B V' := by
  obtain ⟨gs, k, hk, circuit, cost, goal⟩ := h
  exact andThen (A := fun V' => ∀ V'' ≥ V', A V'') ⟨gs, k, hk, circuit, cost, fun _ le _ le' => goal _ (le.trans le')⟩
    fun V' le hA => (h'.start_le le).imp fun V'' le' hB => ⟨hA V'' le', hB⟩

/-- One circuit for each member of a family. -/
theorem all_mem (s : Finset ι) {n : ι → ℕ} {A : ι → Submodule R (Y → R) → Prop}
    (h : ∀ i ∈ s, P.Builds V (n i) (A i)) : P.Builds V (∑ i ∈ s, n i) fun V' => ∀ i ∈ s, A i V' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact done (by simp)
  | insert i s hi ih =>
    simp only [sum_insert hi, forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

theorem all [Fintype ι] {A : ι → Submodule R (Y → R) → Prop} (h : ∀ i, P.Builds V n (A i)) :
    P.Builds V (Fintype.card ι * n) fun V' => ∀ i, A i V' := by
  simpa using all_mem univ fun i _ => h i

end Builds
end Pricing
end LpnToLwe
