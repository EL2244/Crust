import LongSecrets.Statements
import LongSecrets.Linear.Equivalence
/-!
# Longer secrets (Section 5)

A longer secret is padded and split into blocks, which are handled independently.
-/
noncomputable section
namespace LongSecrets
open Finset LinearScheme
variable {F : Type} [Field F] [Finite F] {L : ℕ} {c : ℝ}

/-- Suppose that `t` blocks of length `L` can be had at `t` times the cost of one. Then multiples of `L` keep the ratio, and other lengths
at most double it. -/
private theorem of_blocks {Has : ℕ → ℝ → Prop} (hL : L ≠ 0) (hc : 0 ≤ c)
    (h : ∀ (ℓ t : ℕ) (c' : ℝ), ℓ ≠ 0 → 0 ≤ c' → ℓ ≤ t * L → t * (c * L) ≤ c' * ℓ → Has ℓ c') :
    (∀ t ≥ 1, Has (t * L) c) ∧ ∀ ℓ ≥ L, Has ℓ (2 * c) := by
  refine ⟨fun t ht => h _ t c (by positivity) hc le_rfl (by push_cast; linarith), fun ℓ hℓ => ?_⟩
  obtain ⟨t, enough, few⟩ : ∃ t, ℓ ≤ t * L ∧ t * L ≤ 2 * ℓ := by
    have := Nat.div_add_mod' ℓ L
    have := Nat.mod_lt ℓ (Nat.pos_of_ne_zero hL)
    exact ⟨ℓ / L + 1, by rw [add_mul]; omega⟩
  replace few : (t * L : ℝ) ≤ 2 * ℓ := mod_cast few
  exact h ℓ t _ (by omega) (by positivity) enough (by linarith [mul_le_mul_of_nonneg_left few hc])

theorem repetition : Repetition := by
  intro F _ _ n L c Γ h
  obtain ⟨hL, hc, σ, realizes, size⟩ := hasScheme_iff.1 h
  refine of_blocks hL hc fun ℓ t c' hℓ hc' enough cost => hasScheme_iff.2 ⟨hℓ, hc', (blocks F ℓ t L).compose fun _ => σ,
    ⟨fun A hA => (reveals_blocks enough).compose size_blocks fun _ _ => realizes.1 A hA,
      fun B hB => (hides_empty _).compose fun _ _ => realizes.2 B hB⟩, fun i => le_trans ?_ cost⟩
  rw [size_compose, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (size i) t.cast_nonneg

variable {ι : Type} {X : ι → Type} (π : LinearProtocol F L X)

/-- On fixed inputs, the messages are the shares of a scheme among the servers. -/
def LinearProtocol.on (x : ∀ i, X i) : LinearScheme F L ι where
  Coins := π.Coins
  Share := π.Message
  share i := π.encode i (x i)

open LinearMap in
/-- Run the protocol independently on each of `t` blocks of a secret of length `ℓ`. -/
def LinearProtocol.repeated (ℓ t : ℕ) : LinearProtocol F ℓ X where
  Coins := (blocks F ℓ t L).Coins × (Fin t → π.Coins)
  Message i := Fin t → π.Message i
  encode i a := pi fun j => π.encode i a ∘ₗ
    (pad F _ _ ∘ₗ (blocks F ℓ t L).share j ∘ₗ (fst F _ _).prod (fst F _ _ ∘ₗ snd F _ _)).prod (proj j ∘ₗ snd F _ _ ∘ₗ snd F _ _)

theorem repetition_of_protocols : RepetitionOfProtocols := by
  intro F _ _ ι _ X f L c h
  have := Fintype.ofFinite ι
  obtain ⟨hL, hc, π, isFor, size⟩ := hasProtocol_iff.1 h
  refine of_blocks hL hc fun ℓ t c' hℓ hc' enough cost => hasProtocol_iff.2 ⟨hℓ, hc', π.repeated ℓ t,
    ⟨fun x hx s r zero => ?_, fun x hx s => ?_⟩, fun i => le_trans ?_ cost⟩
  · exact (reveals_blocks enough).compose (τ := fun _ => π.on x) (A := univ) size_blocks
      (fun _ _ s r zero => isFor.reveals x hx s r fun i => zero i (mem_univ i)) s r fun i _ => zero i
  · exact ((hides_empty (blocks F ℓ t L)).compose (τ := fun _ => π.on x) (A := univ)
      (fun _ _ s => (isFor.hides x hx s).imp fun _ zero i _ => zero i) s).imp fun _ zero i => zero i (mem_univ i)
  · rw [show (π.repeated ℓ t).size i = ∑ _j : Fin t, π.size i from Module.finrank_pi_fintype F (M := fun _ : Fin t => π.Message i),
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (size i) t.cast_nonneg

end LongSecrets
