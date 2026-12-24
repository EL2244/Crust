import PolyMultipliers.PinnedFolds
/-! The chain of pinned folds. -/
open Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {F V C X T : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [AddCommGroup C]
  [Module F C] [Fintype X]

lemma chain_aux (col : X → V →ₗ[F] C) (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F)
    (pt : ℕ → T → F) (ε : ℝ≥0) (j : ℕ) :
    ∀ (R A : ℕ) (W : X → (Fin R → Bool) → C) (v : T → F) (P : Prop),
      (∀ R' < R, ∀ t f, val (R' + 1) t f = val R' t (fun b => f (Fin.cons false b)) +
        pt R' t * val R' t fun b => f (Fin.cons true b) - f (Fin.cons false b)) →
      (folds col val ε j R A W).RBR (fun ok => P ∧ ok) → (moved V pt ε R W v).RBR fun o => P ∧
        ∀ g, (∀ t, val 0 t g = o.2.2 t) → A + R * j ≤ #{x | (col x).compLeft _ g = o.2.1 x} →
          ∃ f, (∀ t, val R t f = v t) ∧ g = o.1 f ∧
            #{x | (col x).compLeft _ g = o.2.1 x ∧ ¬ (col x).compLeft _ f = W x} ≤ R * j
  | 0, A, W, v, P, _, h => ⟨h.1, fun g hg _ => ⟨g, hg, rfl, by simp⟩⟩
  | R + 1, A, W, v, P, hv, h => fun s => by
    obtain ⟨bad, b1, b2⟩ := h (fun t => v t - pt R t * s t, s)
    refine ⟨bad, b1, fun α hα => (Proto.rbr_bind _ _).2 ((chain_aux col val pt ε j R (A + j) _ _ _
      (fun R' h => hv R' (Nat.lt_succ_of_lt h))
      (((Proto.rbr_bind _ _).1 (b2 α hα)).mono fun ok ho => and_assoc.2 ho)).mono ?_)⟩
    rintro o ⟨⟨hP, hb⟩, ho⟩
    refine ⟨hP, fun g hg hA => ?_⟩
    dsimp only at hg hA ⊢
    rw [add_mul, one_mul] at hA ⊢
    obtain ⟨f, f1, f2, f3⟩ := ho g hg (by omega)
    have sub : ∀ (p q r : X → Prop), (∀ x, p x → q x ∨ r x) → #{x | p x} ≤ #{x | q x} + #{x | r x} :=
      fun p q r h => (card_le_card fun x hx => by simpa using h x (by simpa using hx)).trans
        (card_union_le _ _)
    obtain ⟨f₀, f₁, a, e, c⟩ := not_not.1 fun hn => hb ⟨f, f1, by
      have := sub (fun x => (col x).compLeft _ g = o.2.1 x) (fun x => (col x).compLeft _ f =
        (fun b => W x (Fin.cons false b)) + α • fun b => W x (Fin.cons true b) - W x (Fin.cons false b))
        _ fun x hx => or_iff_not_imp_left.2 fun h => And.intro hx h
      have h1 := hA.trans (le_of_eq_of_le (by congr) this)
      have h2 := h1.trans (Nat.add_le_add_left (le_of_eq_of_le (by congr) f3) _)
      rw [add_comm (R * j) j, ← add_assoc] at h2
      convert Nat.le_of_add_le_add_right h2, hn⟩
    refine ⟨fun b => if b 0 then f₀ (Fin.tail b) + f₁ (Fin.tail b) else f₀ (Fin.tail b), fun t => ?_, ?_, ?_⟩
    · rw [hv R (Nat.lt_succ_self _)]
      simp [(a t).1, (a t).2]
    · rw [f2, e]
      simp
    · refine le_trans ((card_le_card fun x hx => ?_).trans (card_union_le _ _)) (add_le_add f3 c)
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      refine or_iff_not_imp_left.2 fun h => ⟨not_not.1 fun h' => h ⟨hx.1, h'⟩, fun h' => hx.2 ?_⟩
      funext b
      have e0 := congrFun h'.1 (Fin.tail b)
      have e1 := congrFun h'.2 (Fin.tail b)
      simp only [LinearMap.compLeft_apply, Function.comp] at e0 e1 ⊢
      conv_rhs => rw [← Fin.cons_self_tail b]
      cases b 0 <;> simp [e0, e1]

theorem fold_chain (col : X → V →ₗ[F] C) (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F)
    (pt : ℕ → T → F) (hv : ∀ R t f, val (R + 1) t f = val R t (fun b => f (Fin.cons false b)) +
      pt R t * val R t fun b => f (Fin.cons true b) - f (Fin.cons false b)) {ε : ℝ≥0} {j R A : ℕ}
    {W : X → (Fin R → Bool) → C} {P : Prop} (h : (folds col val ε j R A W).RBR fun ok => P ∧ ok)
    (v : T → F) : (moved V pt ε R W v).RBR fun o => P ∧
      ∀ g, (∀ t, val 0 t g = o.2.2 t) → A + R * j ≤ #{x | (col x).compLeft _ g = o.2.1 x} →
        ∃ f, (∀ t, val R t f = v t) ∧ g = o.1 f ∧
          #{x | (col x).compLeft _ g = o.2.1 x ∧ ¬ (col x).compLeft _ f = W x} ≤ R * j :=
  chain_aux col val pt ε j R A W v P (fun R' _ => hv R') h

theorem pinned_chain {Pt : Type} [Fintype Pt] (col : X → V →ₗ[F] C)
    (val : ∀ R : ℕ, Pt → ((Fin R → Bool) → V) →ₗ[F] F) (pt : ℕ → Pt → F) {A₁ ℒ j₂ j₃ τ R : ℕ}
    (hc : ∀ R' < R, ∀ t f, val (R' + 1) t f = val R' t (fun b => f (Fin.cons false b)) +
      pt R' t * val R' t fun b => f (Fin.cons true b) - f (Fin.cons false b))
    {η₀ : ℝ} (h₀ : 0 ≤ η₀) (hv : ∀ R' ≤ R, ∀ v ≠ 0, Pr (fun p => val R' p v = 0) ≤ η₀)
    (h₂ : 0 < j₂) (h₃ : 0 < j₃) (hℒ : ∀ R' ≤ R, ∀ W : X → (Fin R' → Bool) → C,
      {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}}.encard ≤ ℒ) {θ : ℕ → ℝ} (hθ : ∀ i, 0 < θ i)
    (hη : ∀ i < R, (Fintype.card F * ℒ / j₃) ^ 3 * η₀ ^ τ ≤ θ i ^ (i + 1)) {ε₁ ε : ℝ≥0}
    (hε₁ : ℒ.choose 2 * η₀ ^ τ + ∑ i ∈ range R, θ i ≤ ε₁)
    (hε : (Fintype.card X / j₂ + j₃) / Fintype.card F + ∑ i ∈ range R, θ i ≤ ε)
    (W : X → (Fin R → Bool) → C) :
    (Proto.coin ε₁ (Fin τ → Pt) fun χ => .send (Fin τ → F) fun v =>
      (moved V (fun R t => pt R (χ t)) ε R W v).bind fun o => .done
        (Set.InjOn (fun f t => val R (χ t) f) {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}} ∧
        ∀ g, (∀ t, val 0 (χ t) g = o.2.2 t) → A₁ + R * j₂ ≤ #{x | (col x).compLeft _ g = o.2.1 x} →
          ∃ f, (∀ t, val R (χ t) f = v t) ∧ g = o.1 f ∧
            #{x | (col x).compLeft _ g = o.2.1 x ∧ ¬ (col x).compLeft _ f = W x} ≤ R * j₂)).RBR id := by
  obtain ⟨bad, b1, b2⟩ := pinned_folds col val h₀ hv h₂ h₃ hℒ hθ hη hε₁ hε W
  refine ⟨bad, b1, fun χ hχ v => (Proto.rbr_bind _ _).2 ?_⟩
  have h := (Proto.rbr_bind _ _).1 (b2 χ hχ)
  exact chain_aux col (fun R t => val R (χ t)) (fun R t => pt R (χ t)) ε j₂ R A₁ W v _
    (fun R' hR t f => hc R' hR (χ t) f) h
end PolyMultLevels
