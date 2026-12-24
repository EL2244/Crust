import Shared.Probability.Concentration.Jensen
import RandomShortening.Predictors

/-!
# The value of a predictor

The value of a predictor bounds the entropy of a label from above, and small bias bounds it from below.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule Real

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A label can be coded with the predictor, with its place on the list, or as a blank, whichever is shortest. -/
theorem entropy_label_le_value (ν : Law V) (P : Predictor F V) {D : ℕ} {Ω : Finset V} (short : #Ω ≤ 2 ^ D) :
    (ν.map (label Ω P.Θ)).entropy ≤ ν.ex (P.surprise D) + 3 := by
  classical
  let residue (x : V) := some (P.Θ.mkQ x)
  let onList := unifOn (insert 0 Ω) (insert_nonempty _ _)
  let mixture := (unif (Fin 3)).bind ![P.guess.map residue, onList.map residue, Law.pure none]
  have likely (x : V) : max (P.guess.pr (· - x ∈ P.Θ)) (2⁻¹ ^ D) / 2 ^ 3 ≤ mixture.mass (label Ω P.Θ x) := by
    have mass (y) : mixture.mass y =
        ((P.guess.map residue).mass y + (onList.map residue).mass y + (Law.pure none).mass y) / 3 := by
      simp [mixture, Law.mass_bind, ex_unif, Fin.sum_univ_three]
    have h₁ := (P.guess.map residue).mass_nonneg (label Ω P.Θ x)
    have h₂ := (onList.map residue).mass_nonneg (label Ω P.Θ x)
    have h₃ := (Law.pure none).mass_nonneg (label Ω P.Θ x)
    rw [mass, div_le_iff₀ (by norm_num), max_le_iff]
    by_cases hx : x ∈ Ω
    · have guessed : (P.guess.map residue).mass (label Ω P.Θ x) = P.guess.pr (· - x ∈ P.Θ) :=
        P.guess.pr_congr fun y => by simp [residue, label, hx, Submodule.Quotient.eq]
      have listed : onList.mass x ≤ (onList.map residue).mass (label Ω P.Θ x) :=
        onList.mass_le_pr (E := (residue · = label Ω P.Θ x)) (by simp [residue, label, hx])
      have : (2⁻¹ : ℝ) ^ D * 2⁻¹ ≤ onList.mass x := by
        have : #(insert 0 Ω) ≤ 2 ^ (D + 1) := by have := card_insert_le 0 Ω; have := D.one_le_two_pow; omega
        rw [mass_unifOn, ite_eq_left (mem_insert_of_mem hx), ← pow_succ, inv_pow, one_div]
        exact inv_anti₀ (Nat.cast_pos.2 (insert_nonempty _ _).card_pos) (by exact_mod_cast this)
      constructor <;> linarith
    · have blank : (Law.pure none).mass (label Ω P.Θ x) = 1 := by simp [label, hx, Law.mass_pure]
      have := P.guess.pr_le_one (· - x ∈ P.Θ)
      have : (2⁻¹ : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      constructor <;> linarith
  have pos (x : V) : 0 < max (P.guess.pr (· - x ∈ P.Θ)) (2⁻¹ ^ D) := lt_max_of_lt_right (by positivity)
  have pos' (x : V) := div_pos (pos x) (pow_pos two_pos 3)
  calc (ν.map (label Ω P.Θ)).entropy ≤ ν.ex fun x => -logb 2 (mixture.mass (label Ω P.Θ x)) :=
        Law.entropy_le_crossEntropy fun y hy => by
          obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hy
          exact Law.mem_support_iff_pos.2 ((pos' x).trans_le (likely x))
    _ ≤ ν.ex fun x => P.surprise D x + 3 := ν.ex_mono fun x => by
        have := logb_le_logb_of_le one_lt_two (pos' x) (likely x)
        rw [logb_div (pos x).ne' (by norm_num), logb_two_two_pow] at this
        rw [Predictor.surprise]
        push_cast at this
        linarith
    _ = _ := by rw [Law.ex_add, Law.ex_const]

/-- Modulo everything, there is nothing to predict. -/
theorem predicts_top (p : Params F) (ν : Law V) {e : ℕ} {f : ℝ} (he : finrank F V ≤ e) (hf : 0 ≤ f) :
    Predicts p e f ν ⟨⊤, Law.pure 0⟩ := by
  have : (2⁻¹ : ℝ) ^ p.D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨(finrank_top F V).trans_le he, ν.ex_le_const fun x => ?_⟩
  rwa [Predictor.surprise, Law.pr_eq_one _ fun _ => mem_top, max_eq_left this, logb_one, neg_zero]

/-- **Equation (8.1).** A bias of `2⁻ᵍ` keeps the value of every predictor above `g - 3`. -/
theorem Predicts.le_value [Finite F] [Finite V] {p : Params F} {e : ℕ} {f : ℝ} {ν : Law V} {P : Predictor F V}
    (h : Predicts p e f ν P) (flat : Flat F p.β ν) (room : e + p.g < finrank F V) : p.g - 3 ≤ f := by
  have coset (y : V) : ν.pr (y - · ∈ P.Θ) ≤ 4 * p.β := by
    refine (ν.pr_mono fun x hx => ?_).trans (flat.pr_le_of_le_codim (U := P.Θ ⊔ span F {y}) ?_)
    · simpa using sub_mem (mem_sup_right (mem_span_singleton_self y)) (mem_sup_left hx)
    · have := finrank_add_codim (P.Θ ⊔ span F {y})
      have := finrank_add_le_finrank_add_finrank P.Θ (span F {y})
      have : finrank F (span F {y}) ≤ 1 := by simpa using finrank_span_le_card (R := F) {y}
      have := h.excess
      omega
  let right (x : V) := max (P.guess.pr (· - x ∈ P.Θ)) (2⁻¹ ^ p.D)
  have pos (x : V) : 0 < right x := lt_max_of_lt_right (by positivity)
  have rare : ν.ex right ≤ 2 ^ 3 * p.β := by
    have guessed : (ν.ex fun x => P.guess.pr (· - x ∈ P.Θ)) ≤ 4 * p.β :=
      (ν.ex_comm P.guess _).trans_le (P.guess.ex_le_const coset)
    have cap : (2⁻¹ : ℝ) ^ p.D ≤ p.β := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := p.sizes; omega)
    have := ν.ex_mono (φ := right) fun x => max_le_add_of_nonneg (Law.pr_nonneg _ _) (by positivity)
    rw [Law.ex_add, Law.ex_const] at this
    linarith [p.β_pos]
  have jensen := (Law.jensen_logb (μ := ν) fun x _ => pos x).trans (logb_le_logb_of_le one_lt_two (ν.ex_pos pos) rare)
  rw [logb_mul (by norm_num) p.β_pos.ne', Params.β, inv_pow, logb_inv, logb_two_two_pow, logb_two_two_pow] at jensen
  have value : -ν.ex (fun x => logb 2 (right x)) ≤ f := (ν.ex_neg _).symm.trans_le h.value
  push_cast at jensen
  linarith

end RandomShortening
