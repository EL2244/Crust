import RandomizedEncodings.Calls.Rules

/-! # Masking the state

A decoder that needs to know a few bits `τ y` of the state is given `τ y + μ` instead, for a random mask `μ`. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- Suppose that for each mask `μ` there is an encoding whose decoder uses only `τ y + μ`. Then one more label for each
bit of `τ` gives an encoding without public state. -/
theorem Encodes.of_masked {Y ι κ ρ P : Type} [Finite κ] [Finite ρ] [Finite P] {A : Functionality Y ι} {C : κ → Call Y}
    {T D : ℕ} (τ : Y → P → F2) (E : (P → F2) → Encoder Y ι ρ κ) (d : (P → F2) → (κ → F2) → ι → F2)
    (h : ∀ μ, IsEncoding A (calls C) (E μ) fun y => d (τ y + μ)) (hE : ∀ μ, EncoderDepth (E μ) T)
    (hd : ∀ x, HasMapDepth (d x) D) :
    Encodes A (calls (Sum.elim (fun l => label fun y => τ y l) C)) (T + 2 * Nat.card P + 1) (D + 2 * Nat.card P) := by
  let mask (r : P ⊕ ρ → F2) : P → F2 := fun l => r (.inl l)
  refine ⟨P ⊕ ρ, inferInstance, fun a r y => Sum.elim (τ y + mask r) (E (mask r) a (fun c => r (.inr c)) y),
    fun w => d (fun l => w (.inl l)) fun j => w (.inr j), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := (h 0).card_coins
    simp only [Nat.card_sum]
    omega
  · rintro a ha r (l | j)
    exacts [comp_mem_lookup (fun y => τ y l) (· + mask r l), (h (mask r)).mem a ha (fun c => r (.inr c)) j]
  · exact fun a ha r y => (h (mask r)).correct a ha (fun c => r (.inr c)) y
  · intro a ha y r r' e
    have same_mask : mask r = mask r' := funext fun l => add_left_cancel (a := τ y l) (congrFun e (.inl l))
    rw [same_mask] at e
    have same_coins := (h (mask r')).injective a ha y (fun c => r (.inr c)) (fun c => r' (.inr c))
      (funext fun j => congrFun e (.inr j))
    exact funext (Sum.rec (congrFun same_mask) (congrFun same_coins))
  · rintro y (l | j)
    · exact (HasDepth.const (τ y l)).add (.coin (Sum.inl l))
    · have fixed (μ : P → F2) := (hE μ).apply (e := 0) (HasDepth.argument (ρ := P ⊕ ρ)) (fun c => .coin (Sum.inr c)) y j
      exact (HasDepth.select le_rfl (fun l : P => .coin (Sum.inl l)) fixed).mono (by omega)
  · intro i
    have fixed (x : P → F2) := (hd x).apply (e := 0) (fun j => .coord (Sum.inr j : P ⊕ κ)) i
    exact (HasDepth.select le_rfl (fun l : P => .coord (Sum.inl l)) fixed).mono (by omega)

end RandomizedEncodings
