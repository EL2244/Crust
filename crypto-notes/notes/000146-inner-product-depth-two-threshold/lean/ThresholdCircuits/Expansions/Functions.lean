import ThresholdCircuits.Expansions.Basic

/-!
# Expanding a function, entry by entry

A tensor expands into tensors if each of its entries does, with the same counters. The rules for integers carry over.
The main ones are substitution into a larger network (`linear`) and composition (`bind`).
-/

noncomputable section

namespace ThresholdCircuits.ExpandsInto

open Finset Counters

variable {Ω Ω' : Type} {n n' c c' : ℕ} {T : Ω → ℤ} {μ μ' : ℝ} {Q Q' : Counters → (Ω → ℤ) → Prop}

theorem mono (h : ExpandsInto n T μ c Q) (hμ : μ ≤ μ') (hc : c ≤ c') (hQ : ∀ κ G, Q κ G → Q' κ G) :
    ExpandsInto n T μ' c' Q' :=
  let ⟨O, _, κ, G, card, e, q⟩ := h; ⟨O, _, κ, G, card.trans hc, fun ω => (e ω).mono hμ, fun o => hQ _ _ (q o)⟩

theorem refl (hT : ∀ ω, |(T ω : ℝ)| ≤ μ) (hQ : Q 0 T) : ExpandsInto n T μ 1 Q :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => T, by simp, fun ω => (Expands.refl n _).mono (hT ω), fun _ => hQ⟩

/-- Collect the terms that have the same summary. -/
theorem of_summary {O A : Type} [Fintype O] [DecidableEq A] {κ : O → Counters} {G : O → Ω → ℤ}
    (h : ∀ ω, Expands n (T ω) κ (G · ω) μ) (summary : O → A) {range : Finset A} (mem : ∀ o, summary o ∈ range)
    (hκ : ∀ o o', summary o = summary o' → ∀ r < n, κ o r = κ o' r)
    (hQ : ∀ o, (∃ ω, G o ω ≠ 0) → Q (κ o) fun ω => ∑ o', if summary o' = summary o then G o' ω else 0) :
    ExpandsInto n T μ #range Q := by
  obtain ⟨live, hlive⟩ : ∃ live : Finset O, ∀ o, o ∈ live ↔ ∃ ω, G o ω ≠ 0 :=
    (Set.toFinite {o | ∃ ω, G o ω ≠ 0}).exists_finset
  choose rep alive hrep using fun a : live.image summary => mem_image.1 a.2
  refine ⟨live.image summary, inferInstance, _, _, ?_, fun ω => (h ω).regroup fun φ hφ => ?_,
    fun a => hQ (rep a) ((hlive _).1 (alive a))⟩
  · rw [Fintype.card_coe]
    exact card_le_card (image_subset_iff.2 fun o _ => mem o)
  simp only [Int.cast_sum, mul_sum, hrep]
  refine sum_comm.trans (sum_congr rfl fun o _ => ?_)
  by_cases zero : G o ω = 0
  · simp [zero]
  rw [Fintype.sum_eq_single ⟨_, mem_image_of_mem _ ((hlive o).2 ⟨ω, zero⟩)⟩ fun a ha => by
    rw [ite_eq_right fun e => ha (Subtype.ext e.symm), Int.cast_zero, mul_zero], ite_eq_left rfl, hφ _ _ (hκ _ o (hrep _))]

/-- Lowering the weights lowers the mass. -/
theorem shift (H : ℕ) (h : ExpandsInto n T (2 ^ H * μ) c fun κ => Q (κ + only .weight (-H))) : ExpandsInto n T μ c Q :=
  let ⟨O, _, _, G, card, e, q⟩ := h; ⟨O, _, _, G, card, fun ω => (e ω).shift H, q⟩

/-- Change the argument of the function, and of all its terms. -/
theorem comp {Q' : Counters → (Ω' → ℤ) → Prop} (h : ExpandsInto n T μ c Q) (φ : Ω' → Ω)
    (hQ : ∀ κ G, Q κ G → Q' κ fun ω => G (φ ω)) : ExpandsInto n (fun ω => T (φ ω)) μ c Q' :=
  let ⟨O, _, κ, _, card, e, q⟩ := h; ⟨O, _, κ, _, card, fun ω => e (φ ω), fun o => hQ _ _ (q o)⟩

theorem pullback (h : ExpandsInto n T μ c Q) (φ : Ω' → Ω) :
    ExpandsInto n (fun ω => T (φ ω)) μ c fun κ F => ∃ G, Q κ G ∧ F = fun ω => G (φ ω) :=
  h.comp φ fun _ G h => ⟨G, h, rfl⟩

/-- **Substitution.** An expansion can be put into a larger network `F`, which magnifies its mass. -/
theorem linear [Fintype Ω] {Q' : Counters → (Ω' → ℤ) → Prop} (h : ExpandsInto n T μ c Q) (F : Ω' → Ω → ℤ)
    (hF : ∀ x, ∑ ω, |(F x ω : ℝ)| * μ ≤ μ') (hQ : ∀ κ G, Q κ G → Q' κ fun x => ∑ ω, F x ω * G ω) :
    ExpandsInto n (fun x => ∑ ω, F x ω * T ω) μ' c Q' :=
  let ⟨O, _, κ, _, card, e, q⟩ := h
  ⟨O, _, κ, _, card, fun x => (Expands.linear (F x) e).mono (hF x), fun o => hQ _ _ (q o)⟩

/-- **Composition.** Each term is expanded again, in a way that may depend on the term. -/
theorem bind {ℓ : ℕ} (h : ExpandsInto n T 1 c Q) (hc : c ≤ 2 ^ ℓ)
    (h' : ∀ κ G, Q κ G → ExpandsInto n' G 1 c' fun κ' => Q' (append n κ (κ' + only .weight (-ℓ)))) :
    ExpandsInto (n + n') T 1 (c * c') Q' := by
  obtain ⟨O, _, κ, G, card, e, q⟩ := h
  choose O' _ κ' G' card' e' q' using fun o => h' _ _ (q o)
  refine ⟨Σ o, O' o, inferInstance, fun o => append n (κ o.1) (κ' o.1 o.2 + only .weight (-ℓ)), fun o => G' o.1 o.2, ?_,
    fun ω => (e ω).comp (fun o => ((e' o ω).mono (μ' := 2 ^ ℓ * (2 ^ ℓ)⁻¹) (by simp)).shift ℓ) ?_, fun o => q' o.1 o.2⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun o _ => card' o).trans (by simpa using Nat.mul_le_mul_right c' card)
  · rw [sum_const, card_univ, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast card.trans hc

end ThresholdCircuits.ExpandsInto
