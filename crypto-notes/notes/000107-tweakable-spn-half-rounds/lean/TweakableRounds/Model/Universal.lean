import TweakableRounds.Model.LazySampling

/-! # Using a universal layer -/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv

variable {X Tw Ω β : Type} {w : ℕ} {δ : ℝ}

/-- An event `P` about the layer `T` may depend on `Y`. If every universal layer makes it unlikely, then it stays unlikely given any
event `E` that `Y` decides. -/
theorem UniversalGiven.pr_and_le {μ : Law Ω} {T : Ω → Layer Tw X w} {Y : Ω → β} (h : UniversalGiven δ μ T Y) {E : Ω → Prop}
    (P : Ω → Layer Tw X w → Prop) {bound : ℝ} (decided : ∀ a b, Y b = Y a → E a → E b ∧ (P b (T b) → P a (T b)))
    (unlikely : ∀ a, E a → ∀ layer, Universal δ layer → layer.pr (P a) ≤ bound) :
    (μ.pr fun a => E a ∧ P a (T a)) ≤ bound * μ.pr E := by
  classical
  conv_lhs => rw [← μ.map_bind_cond Y, Law.pr_bind, Law.ex_map]
  rw [μ.pr_eq E, ← Law.ex_const_mul]
  refine μ.ex_mono_support fun a ha => ?_
  have pos := Law.pr_fiber_pos Y ha
  split_ifs with hE
  · rw [mul_one]
    refine le_trans ?_ (unlikely a hE _ (h _ pos))
    exact (μ.cond _).pr_mono_support fun b hb e => (decided a b ((Law.mem_support_cond pos).1 hb).2 hE).2 e.2
  · rw [mul_zero]
    exact (Law.pr_eq_zero_iff.2 fun b hb e => hE (decided b a ((Law.mem_support_cond pos).1 hb).2.symm e.1).1).le

variable [DecidableEq X]

/-- Two states share a block only if one of `w²` equations holds. -/
theorem pr_share_le (μ : Law Ω) {u v : Ω → Fin w → X} (h : ∀ a a', (μ.pr fun z => u z a = v z a') ≤ δ) :
    (μ.pr fun z => Hits (blocks (v z)) (u z)) ≤ w ^ 2 * δ := by
  refine (μ.pr_mono fun z ⟨a, ha⟩ => ?_).trans
    ((μ.pr_exists_le_card_mul_const fun a : Fin w × Fin w => h a.1 a.2).trans_eq (by simp [sq]))
  obtain ⟨a', e⟩ := mem_blocks.1 ha
  exact ⟨(a, a'), e.symm⟩

namespace Universal

variable {layer : Law (Layer Tw X w)}

theorem pr_share_le (h : Universal δ layer) {t t' : Tw} {x x' : Fin w → X} (ne : (t, x) ≠ (t', x')) :
    (layer.pr fun T => Hits (blocks (T t' x')) (T t x)) ≤ w ^ 2 * δ :=
  TweakableRounds.pr_share_le layer fun a a' => h.collision t x a t' x' a' (by grind)

omit [DecidableEq X] in
theorem pr_not_fresh_le (h : Universal δ layer) (nonneg : 0 ≤ δ) {K : Finset X} {p : ℕ} (hK : #K ≤ p) (t : Tw) (x : Fin w → X) :
    (layer.pr fun T => ¬Fresh K (T t x)) ≤ (w * p + w ^ 2) * δ := by
  have hit (a : Fin w) : (layer.pr fun T => ∃ c ∈ K, T t x a = c) ≤ p * δ :=
    (layer.pr_exists_mem_le_card_mul K fun c _ => h.constant t x a c).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hK) nonneg)
  have twice (a : Fin w × Fin w) : (layer.pr fun T => a.1 ≠ a.2 ∧ T t x a.1 = T t x a.2) ≤ δ := by
    by_cases e : a.1 = a.2
    · simpa [e] using nonneg
    · simpa [e] using h.collision t x a.1 t x a.2 (by simpa using e)
  refine (layer.pr_le_add fun T hT => ?_).trans ((add_le_add (layer.pr_exists_le_card_mul_const hit)
    (layer.pr_exists_le_card_mul_const twice)).trans_eq (by simp; ring))
  by_contra none
  exact hT ⟨fun a a' e => not_not.1 fun ne => none (.inr ⟨(a, a'), ne, e⟩), fun a ha => none (.inl ⟨a, _, ha, rfl⟩)⟩

end Universal
end TweakableRounds
