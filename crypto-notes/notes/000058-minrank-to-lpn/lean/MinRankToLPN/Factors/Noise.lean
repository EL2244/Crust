import MinRankToLPN.Factors.Pad

/-!
# Sums of the three kinds of noise

Apart from its bilinear forms, a pad has three terms: few linear forms on `X`, few products in each slice, and a thin term. Tensors of this
shape can be added, and their sizes add up.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K X A S B Y ι : Type} [Field K] [Algebra F2 K] [Fintype Y] [Fintype ι] {u u' r r' n n' w w' : ℕ}
  {E E' : X → A × S × B → Y → K}

theorem finrank_code_le {V : Type} [AddCommGroup V] [Module F2 V] (v : ι → V) : finrank F2 (code v) ≤ card ι :=
  code_eq_span v ▸ finrank_range_le_card (R := F2) v

theorem exists_le_code {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] {L : Submodule F2 V} (h : finrank F2 L ≤ n) :
    ∃ v : Fin n → V, L ≤ code v := by
  obtain ⟨b, -, span⟩ := L.exists_linearIndependent_span_eq rfl
  obtain ⟨pad, -, same⟩ := exists_extension (ι := Fin (finrank F2 L)) V (K := n) (by simpa using h)
  exact ⟨pad b, by rw [same, code_eq_span, span]⟩

/-- `E` is a sum of `u` multiples of linear forms, `r` products in each slice and a thin term. -/
def IsNoise (u r n w : ℕ) (E : X → A × S × B → Y → K) : Prop :=
  ∃ (L : Submodule F2 (A × S × B → Y → K)) (β : S → Submodule F2 (B → Y → K)) (N : Submodule K (Y → K)),
    finrank F2 L ≤ u ∧ (∀ ℓ, finrank F2 (β ℓ) ≤ r) ∧ IsThin N n w ∧
    ∀ i, ∃ left ∈ L, ∃ products rest : A × S × B → Y → K,
      (∀ a ℓ, (fun b => products (a, ℓ, b)) ∈ β ℓ) ∧ (∀ c, rest c ∈ N) ∧ E i = left + products + rest

theorem isThin_bot : IsThin (⊥ : Submodule K (Y → K)) n w := (IsThin.of_finrank (by simp)).mono (Nat.zero_le _) le_rfl

namespace IsNoise

theorem of_thin {N : Submodule K (Y → K)} (thin : IsThin N n w) (mem : ∀ i c, E i c ∈ N) : IsNoise u r n w E :=
  ⟨⊥, fun _ => ⊥, N, by simp, by simp, thin, fun i => ⟨0, zero_mem _, 0, E i, fun _ _ => zero_mem _, mem i, by simp⟩⟩

theorem of_left (v : ι → A × S × B → Y → K) (few : card ι ≤ u) (mem : ∀ i, E i ∈ code v) : IsNoise u r n w E :=
  ⟨code v, fun _ => ⊥, ⊥, (finrank_code_le v).trans few, by simp, isThin_bot,
    fun i => ⟨E i, mem i, 0, 0, fun _ _ => zero_mem _, fun _ => zero_mem _, by simp⟩⟩

theorem of_products (β : S → Fin r → B → Y → K) (mem : ∀ i a ℓ, (fun b => E i (a, ℓ, b)) ∈ code (β ℓ)) : IsNoise u r n w E :=
  ⟨⊥, fun ℓ => code (β ℓ), ⊥, by simp, fun ℓ => (finrank_code_le _).trans (by simp), isThin_bot,
    fun i => ⟨0, zero_mem _, E i, 0, mem i, fun _ => zero_mem _, by simp⟩⟩

variable [Finite K] [Finite A] [Finite S] [Finite B]

theorem add (h : IsNoise u r n w E) (h' : IsNoise u' r' n' w' E') : IsNoise (u + u') (r + r') (n + n') (w + w') (E + E') := by
  obtain ⟨L, β, N, hL, hβ, hN, h⟩ := h
  obtain ⟨L', β', N', hL', hβ', hN', h'⟩ := h'
  refine ⟨L ⊔ L', fun ℓ => β ℓ ⊔ β' ℓ, N ⊔ N', (L.finrank_add_le_finrank_add_finrank L').trans (by omega),
    fun ℓ => ((β ℓ).finrank_add_le_finrank_add_finrank _).trans (Nat.add_le_add (hβ ℓ) (hβ' ℓ)), hN.sup hN', fun i => ?_⟩
  obtain ⟨l, hl, p, e, hp, he, eq⟩ := h i
  obtain ⟨l', hl', p', e', hp', he', eq'⟩ := h' i
  exact ⟨l + l', Submodule.add_mem_sup hl hl', p + p', e + e', fun a ℓ => Submodule.add_mem_sup (hp a ℓ) (hp' a ℓ),
    fun c => Submodule.add_mem_sup (he c) (he' c), by rw [Pi.add_apply, eq, eq']; abel⟩

theorem sum {E : ℕ → X → A × S × B → Y → K} (k : ℕ) (h : ∀ c < k, IsNoise u r n w (E c)) :
    IsNoise (k * u) (k * r) (k * n) (k * w) (∑ c ∈ Finset.range k, E c) := by
  induction k with
  | zero => exact of_thin isThin_bot fun _ _ => zero_mem _
  | succ k ih => simpa only [Finset.sum_range_succ, Nat.succ_mul] using (ih fun c lt => h c (by omega)).add (h k (by omega))

/-- With any bilinear forms added, such noise is the tensor of a pad. -/
theorem exists_pad {f : ℕ} (h : IsNoise u r n w E) (hu : u ≤ u') (hr : r ≤ r') (hn : n ≤ n') (hw : w ≤ w')
    (Γ : Fin f → A × S × B → K) : ∃ (p : Pad K X A S B Y u' f (Fin r')) (U : _) (Υ : _),
      p.Thin n' w' ∧ p.Γ = Γ ∧ ∀ P i, p.tensor U P Υ i = forms Γ (P i) + E i := by
  obtain ⟨L, β, N, hL, hβ, hN, h⟩ := h
  obtain ⟨left, spans⟩ := exists_le_code (hL.trans hu)
  choose right spans' using fun ℓ => exists_le_code ((hβ ℓ).trans hr)
  choose l hl p rest hp mem eq using h
  choose U hU using fun i => mem_code.1 (spans (hl i))
  choose Υ hΥ using fun i a ℓ => mem_code.1 (spans' ℓ (hp i a ℓ))
  refine ⟨⟨left, Γ, right, rest⟩, U, fun i c => Υ i c.1 c.2.1 c.2.2, ⟨N, hN.mono hn hw, mem⟩, rfl, fun P i => ?_⟩
  have products : (mix right fun c => Υ i c.1 c.2.1 c.2.2) = p i :=
    funext fun c => (codeword_at (right c.2.1) (Υ i c.1 c.2.1) c.2.2).symm.trans (congrFun (hΥ i c.1 c.2.1) c.2.2)
  simp only [Pad.tensor, hU, products, eq]
  abel

end IsNoise

end MinRankToLPN.Factors
