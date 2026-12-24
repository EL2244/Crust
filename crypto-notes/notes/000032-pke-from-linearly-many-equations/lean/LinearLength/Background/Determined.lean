import LinearLength.Background.Codes
import Shared.Probability.Basic

/-! # An event that determines some coordinates from the others is unlikely -/

noncomputable section

namespace LinearLength
open Finset

variable {E F α : Type} [Fintype E]

theorem pr_le_pow_of_determined (μ : E → Law α) (D : Finset E) {p : ℝ} (nonneg : 0 ≤ p)
    (spread : ∀ e ∈ D, ∀ a, (μ e).mass a ≤ p) {B : (E → α) → Prop}
    (determined : ∀ x y, B x → B y → (∀ e ∉ D, x e = y e) → ∀ e ∈ D, x e = y e) : (Law.pi μ).pr B ≤ p ^ #D := by
  classical
  -- Draw the coordinates in `D` last.
  rw [← Law.pi_resample μ (· ∈ D), Law.pr_bind]
  refine Law.ex_le_const _ fun x => ?_
  rw [Law.pr_map]
  by_cases possible : ∃ y : E → α, B fun e => if e ∈ D then y e else x e
  · obtain ⟨y, hy⟩ := possible
    calc _ ≤ (Law.pi μ).pr fun z => ∀ e ∈ D, z e = y e := Law.pr_mono _ fun z hz e he => by
          simpa [he] using determined _ _ hz hy (fun e he => by simp [he]) e he
      _ = ∏ e ∈ D, (μ e).mass (y e) := Law.pr_pi_forall_mem μ D fun e a => a = y e
      _ ≤ p ^ #D := (prod_le_prod₀ (fun e _ => Law.mass_nonneg ..) fun e he => spread e he _).trans_eq (prod_const p)
  · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (pow_nonneg nonneg _)

/-- A random word is unlikely to lie in a small code `W`, if its coordinates in `S` are one-to-one images of independent
uniform values. -/
theorem pr_mem_le [Field F] [Fintype α] [Nonempty α] (φ : E → α → F) (S : Finset E)
    (injective : ∀ e ∈ S, (φ e).Injective) (W : LinearCode F E) {d : ℝ} (small : W.dim + d ≤ #S) :
    (unif (E → α)).pr (fun x => (fun e => φ e (x e)) ∈ W) ≤ (Fintype.card α : ℝ) ^ (-d) := by
  classical
  obtain ⟨I, -, size, -, determines⟩ := exists_information_set W univ
  have one : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have rest : (#S : ℝ) ≤ #(S \ I) + W.dim := by
    rw [restricted_univ] at size
    rw [← size]
    exact_mod_cast card_le_card_sdiff_add_card
  calc _ ≤ (1 / Fintype.card α : ℝ) ^ #(S \ I) := by
        rw [unif_fun]
        refine pr_le_pow_of_determined _ _ (by positivity) (fun _ _ a => (mass_unif a).le) fun x y hx hy same e he => ?_
        refine injective e (mem_sdiff.1 he).1
          (sub_eq_zero.1 (determines _ (W.sub_mem hx hy) (fun i hi => ?_) e (mem_univ e)))
        simp [same i (by simp [hi])]
    _ = (Fintype.card α : ℝ) ^ (-#(S \ I) : ℝ) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast, one_div, inv_pow]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith)

/-- A union bound over those `i` that have the property `P`. -/
theorem pr_exists_and_le {ι : Type} [Fintype ι] (μ : Law α) {P : ι → Prop} {B : ι → α → Prop} {p : ℝ} (nonneg : 0 ≤ p)
    (each : ∀ i, P i → μ.pr (B i) ≤ p) : μ.pr (fun a => ∃ i, P i ∧ B i a) ≤ Fintype.card ι * p := by
  refine μ.pr_exists_le_card_mul_const fun i => ?_
  by_cases has : P i
  · exact (μ.pr_mono fun _ => And.right).trans (each i has)
  · exact (μ.pr_eq_zero fun _ both => has both.1).trans_le nonneg

end LinearLength
