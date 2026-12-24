import SatTimeSpace.Definitions.Exponents
/-!
# States, and two facts about derivations (Section 11.1)
-/
namespace SatTimeSpace.RuleSystem

variable {sys : System} {σ : State} {c c' u v b a ρ w L τ τ' : ℝ}

theorem rhoBar_zero : rhoBar sys c 0 τ = c * τ := ite_eq_left rfl

theorem rhoBar_withHiding (hL : L ≠ 0) : rhoBar .withHiding c L τ = τ - L := ite_eq_right hL

theorem rhoBar_withoutHiding (hL : L ≠ 0) : rhoBar .withoutHiding c L τ = 0 := ite_eq_right hL

theorem rhoBar_bounds (hL : L ≠ 0) (long : L ≤ τ) :
    0 ≤ rhoBar sys c L τ ∧ rhoBar sys c L τ ≤ τ - L := by
  cases sys
  · rw [rhoBar_withHiding hL]; exact ⟨sub_nonneg.2 long, le_rfl⟩
  · rw [rhoBar_withoutHiding hL]; exact ⟨le_rfl, sub_nonneg.2 long⟩

/-! ## If the conclusion of a rule is a state in the paper's sense, so are its premises -/

structure State.Valid (σ : State) : Prop where
  u_nonneg : 0 ≤ σ.u
  v_nonneg : 0 ≤ σ.v
  b_nonneg : 0 ≤ σ.b
  ρ_nonneg : 0 ≤ σ.ρ
  ρ_le : σ.ρ ≤ σ.a
  no_input : σ.b = 0 → σ.ρ = σ.a

namespace State.Valid

theorem subdivision (h : Valid ⟨u, v, b, a, ρ⟩) (w_nonneg : 0 ≤ w) (w_le : w ≤ a) :
    Valid ⟨u, v + w, b, a - w, min ρ (a - w)⟩ :=
  ⟨h.u_nonneg, add_nonneg h.v_nonneg w_nonneg, h.b_nonneg, le_min h.ρ_nonneg (sub_nonneg.2 w_le),
    min_le_right _ _, fun zero => min_eq_right ((sub_le_self a w_nonneg).trans (h.no_input zero).ge)⟩

theorem inputRemoval (h : Valid ⟨u, v, b, a, ρ⟩) : Valid ⟨u + v, 0, 0, a, a⟩ :=
  ⟨add_nonneg h.u_nonneg h.v_nonneg, le_rfl, le_rfl, h.ρ_nonneg.trans h.ρ_le, le_rfl, fun _ => rfl⟩

theorem slowdown_first (h : Valid ⟨u, v, b, a, ρ⟩) : Valid ⟨0, 0, b, a, ρ⟩ :=
  ⟨le_rfl, le_rfl, h.b_nonneg, h.ρ_nonneg, h.ρ_le, h.no_input⟩

theorem slowdown_second (hc : 1 ≤ c) (hu : 0 ≤ u) (hL : 0 ≤ L) (long : L ≤ τ) :
    Valid ⟨u, 0, L, c * τ, rhoBar sys c L τ⟩ := by
  have slower : τ ≤ c * τ := le_mul_of_one_le_left (hL.trans long) hc
  by_cases zero : L = 0
  · rw [zero, rhoBar_zero]
    exact ⟨hu, le_rfl, le_rfl, (hL.trans long).trans slower, le_rfl, fun _ => rfl⟩
  · obtain ⟨low, high⟩ := rhoBar_bounds (sys := sys) (c := c) zero long
    exact ⟨hu, le_rfl, hL, low, high.trans ((sub_le_self τ hL).trans slower), fun h => absurd h zero⟩

end State.Valid

/-! ## Monotonicity -/

/-- Fact (i): τ may be increased. -/
theorem Derivable.weaken (h : Derivable sys c σ τ) (more : τ ≤ τ') : Derivable sys c σ τ' := by
  induction h generalizing τ' with
  | execution time => exact .execution (time.trans more)
  | subdivision w low high _ ih => exact .subdivision w low high (ih more)
  | inputRemoval few _ ih => exact .inputRemoval few (ih more)
  | slowdown u₁ L τ₁ hu hb hL room first _ _ ih => exact .slowdown u₁ L τ₁ hu hb hL room first (ih more)

/-- Fact (iii): c may be decreased, and ρ increased. In Slowdown, τ₁ becomes c τ₁ / c'. -/
theorem Derivable.mono (h : Derivable sys c σ τ) (hc : 1 ≤ c') (smaller : c' ≤ c) (hb : 0 ≤ σ.b)
    (ρ' : ℝ) (low : σ.ρ ≤ ρ') (high : ρ' ≤ σ.a) : Derivable sys c' { σ with ρ := ρ' } τ := by
  induction h generalizing ρ' with
  | execution time => exact .execution time
  | subdivision w w_nonneg w_le _ ih =>
    exact .subdivision w w_nonneg w_le (ih hb _ (min_le_min low le_rfl) (min_le_right _ _))
  | inputRemoval few _ ih =>
    exact .inputRemoval (le_antisymm high (few.ge.trans low)) (ih le_rfl _ le_rfl le_rfl)
  | slowdown u₁ L τ₁ hu holds_input long room _ _ first second =>
    have c_pos : 0 < c' := by linarith
    have hL : 0 ≤ L := le_trans hb holds_input
    obtain ⟨t, same⟩ : ∃ t, c * τ₁ = c' * t := ⟨_, (mul_div_cancel₀ _ c_pos.ne').symm⟩
    have more : τ₁ ≤ t :=
      le_of_mul_le_mul_left (same ▸ mul_le_mul_of_nonneg_right smaller (hL.trans long)) c_pos
    refine .slowdown u₁ L t hu holds_input (long.trans more) room ((first hb ρ' low high).weaken more) ?_
    rw [← same]
    refine second hL (rhoBar sys c' L t) ?_
      ((State.Valid.slowdown_second hc hu hL (long.trans more)).ρ_le.trans same.ge)
    by_cases zero : L = 0 <;> cases sys <;> simp [rhoBar, zero, same, more]

theorem Succeeds.mono (h : Succeeds sys c) (hc : 1 ≤ c') (smaller : c' ≤ c) : Succeeds sys c' :=
  let ⟨τ, fast, derivation⟩ := h
  ⟨τ, fast.trans_le (one_div_le_one_div_of_le (by linarith) smaller),
    derivation.mono hc smaller le_rfl 1 le_rfl le_rfl⟩

end SatTimeSpace.RuleSystem
