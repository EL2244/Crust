import Shared.Cryptography.Ideal.Simulation

/-!
# Short certificates give a short decision tree

This is the argument of Blum, Impagliazzo and Rudich, which is the heart of Lemma 10.5.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Cryptography Finset Function

variable {Q R α : Type} {a b k : ℕ}

/-- Whenever an oracle has the property `P`, some `k` of its values show this. -/
def Certified (k : ℕ) (P : (Q → R) → Prop) : Prop :=
  ∀ O, P O → ∃ S : Finset Q, #S ≤ k ∧ ∀ O', (∀ q ∈ S, O' q = O q) → P O'

/-- The queries of a run are a certificate for its output. -/
theorem certified_of_hasQueries {f : (Q → R) → α} (h : HasQueries f k) (y : α) : Certified k (f · = y) := by
  classical
  obtain ⟨A, few, run⟩ := h
  exact fun O hO => ⟨(A.asked O).toFinset, few.card_le O, fun O' same =>
    (run O').symm.trans ((QueryAlg.run_congr fun q hq => same q (List.mem_toFinset.2 hq)).trans ((run O).trans hO))⟩

theorem Certified.exists {P : α → (Q → R) → Prop} (h : ∀ r, Certified k (P r)) : Certified k fun O => ∃ r, P r O :=
  fun O ⟨r, hr⟩ => let ⟨S, small, shows⟩ := h r O hr; ⟨S, small, fun O' same => ⟨r, shows O' same⟩⟩

/-- Two incompatible properties with certificates of sizes `a` and `b` can be told apart with `a * b` queries. Check any
certificate for the second against the oracle. If the first holds, this uncovers a point of its certificate. -/
theorem Certified.exists_separator {P₀ P₁ : (Q → R) → Prop} (h₀ : Certified a P₀) (h₁ : Certified b P₁)
    (incompatible : ∀ O, P₀ O → ¬P₁ O) (x₀ x₁ : α) :
    ∃ f : (Q → R) → α, HasQueries f (a * b) ∧ ∀ O, (P₀ O → f O = x₀) ∧ (P₁ O → f O = x₁) := by
  classical
  induction a generalizing P₀ P₁ with
  | zero =>
    by_cases some : ∃ O, P₀ O
    · obtain ⟨O₀, hO₀⟩ := some
      obtain ⟨S, empty, shows⟩ := h₀ O₀ hO₀
      obtain rfl : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 empty)
      exact ⟨fun _ => x₀, .const _, fun O => ⟨fun _ => rfl, fun h => (incompatible O (shows O (by simp)) h).elim⟩⟩
    · exact ⟨fun _ => x₁, .const _, fun O => ⟨fun h => (some ⟨O, h⟩).elim, fun _ => rfl⟩⟩
  | succ a ih =>
    by_cases none : ¬∃ O, P₁ O
    · exact ⟨fun _ => x₀, .const _, fun O => ⟨fun _ => rfl, fun h => (none ⟨O, h⟩).elim⟩⟩
    obtain ⟨O₁, hO₁⟩ := not_not.1 none
    obtain ⟨S, small, shows⟩ := h₁ O₁ hO₁
    -- Once the values on `S` are known, the certificates for `P₀` are shorter.
    have shorter (v : S → R) : Certified a fun O => P₀ (updateFinset O S v) := fun O hO => by
      obtain ⟨S₀, small₀, shows₀⟩ := h₀ _ hO
      obtain ⟨q, hq₀, hq⟩ : ∃ q ∈ S₀, q ∈ S := by
        by_contra! apart
        exact incompatible (updateFinset O S (O₁ ·)) (shows₀ _ fun q hq => by simp [updateFinset, apart q hq])
          (shows _ fun q hq => by simp [updateFinset, hq])
      refine ⟨S₀.erase q, by rw [card_erase_of_mem hq₀]; omega, fun O' same => shows₀ _ fun p hp => ?_⟩
      by_cases known : p ∈ S
      · simp [updateFinset, known]
      · simp [updateFinset, same p (mem_erase.2 ⟨fun e => known (e ▸ hq), hp⟩)]
    have still (v : S → R) : Certified b fun O => P₁ (updateFinset O S v) := fun O hO =>
      let ⟨S₁, small₁, shows₁⟩ := h₁ _ hO
      ⟨S₁, small₁, fun O' same => shows₁ _ fun p hp => by simp [updateFinset, same p hp]⟩
    choose f few right using fun v => ih (shorter v) (still v) fun O => incompatible _
    have read : HasQueries (fun O : Q → R => S.restrict O) b :=
      (HasQueries.pi fun q : S => .query q.1).mono (by simpa using small)
    refine ⟨fun O => f (S.restrict O) O, (read.bind few).mono (by rw [Nat.succ_mul, add_comm]), fun O => ?_⟩
    simpa only [updateFinset_restrict] using right (S.restrict O) O

end PerfectCorrectness.Separation
