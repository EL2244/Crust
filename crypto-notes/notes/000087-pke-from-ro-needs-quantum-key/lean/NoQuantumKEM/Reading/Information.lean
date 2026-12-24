import NoQuantumKEM.Background.Tables

/-!
# A public key says little about the oracle

A key of `S` bits can make an event at most `2 ^ S` times as likely as it is for a uniform oracle. This is all that the
attacks use about the way in which the keys depend on the oracle.
-/

noncomputable section
namespace NoQuantumKEM

variable {X Y : Register} {P : Type} {pk : (X → Y) → Law P} {S : ℕ} {b : ℝ}

/-- The joint distribution of the public key and a uniform oracle, if `pk H` is that of the key given the oracle. -/
def joint (pk : (X → Y) → Law P) : Law (P × (X → Y)) := (unif (X → Y)).bind fun H => (pk H).map (·, H)

/-- **Inequality (9.1).** The public key reveals at most `S` bits about the oracle. -/
def RevealsAtMost (pk : (X → Y) → Law P) (S : ℕ) : Prop := ∃ μ : Law P, ∀ H p, (pk H).mass p ≤ 2 ^ S * μ.mass p

namespace RevealsAtMost
variable [Fintype P]

/-- A string of `S` bits reveals at most `S` bits. -/
theorem of_card_le (short : Fintype.card P ≤ 2 ^ S) : RevealsAtMost pk S := by
  have := (pk Classical.ofNonempty).nonempty
  refine ⟨unif P, fun H p => ((pk H).mass_le_one p).trans ?_⟩
  rw [mass_unif, mul_one_div, one_le_div (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast short

theorem ex_le (h : RevealsAtMost pk S) {F : P → (X → Y) → ℝ} (nonneg : ∀ p H, 0 ≤ F p H)
    (small : ∀ p, (unif (X → Y)).ex (F p) ≤ b) : (joint pk).ex (fun ω => F ω.1 ω.2) ≤ 2 ^ S * b := by
  obtain ⟨μ, dense⟩ := h
  have each (H : X → Y) : (pk H).ex (F · H) ≤ 2 ^ S * μ.ex (F · H) := by
    simp only [Law.ex_eq_sum_mass, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (dense H p) (nonneg p H)
  refine ((unif (X → Y)).ex_mono each).trans ?_
  rw [Law.ex_const_mul, Law.ex_comm]
  exact mul_le_mul_of_nonneg_left (μ.ex_le_const small) (by positivity)

/-- **Inequality (9.2).** -/
theorem pr_le (h : RevealsAtMost pk S) {E : P → (X → Y) → Prop} (rare : ∀ p, (unif (X → Y)).pr (E p) ≤ b) :
    (joint pk).pr (fun ω => E ω.1 ω.2) ≤ 2 ^ S * b := by
  classical
  simp only [Law.pr_eq] at rare ⊢
  exact h.ex_le (F := fun p H => if E p H then 1 else 0) (fun _ _ => by split_ifs <;> norm_num) rare

/-- The same for an event that is rare in each leaf of each tree. -/
theorem pr_le_of_rare_in_leaves (h : RevealsAtMost pk S) (T : P → DecisionTree X Y)
    {E : P → Table X Y → (X → Y) → Prop} (rare : ∀ p D, (unif (X → Y)).pr (fun U => E p D (reprogram D U)) ≤ b) :
    (joint pk).pr (fun ω => E ω.1 (leaf (T ω.1) ω.2) ω.2) ≤ 2 ^ S * b :=
  h.pr_le (E := fun p H => E p (leaf (T p) H) H) fun p =>
    (pr_given_leaf (T p) (E p)).trans_le (Law.ex_le_const _ fun _ => rare p _)

end RevealsAtMost

end NoQuantumKEM
