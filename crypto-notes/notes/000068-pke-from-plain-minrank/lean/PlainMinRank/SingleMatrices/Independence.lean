import PlainMinRank.Rules.FamilyPads
import PlainMinRank.Garbling

/-!
# Corollary 8.6 for common-support pads, with the paper's numbers

Garbling turns pads into a product pad, whose public families, secret and noise are independent. Only such a pad can be blown up.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity

variable {𝒟 : Tests} {ε ε' : ℝ}

/-- A product pad may be enlarged by public elements that are zero. -/
theorem ProductPad.enlarge {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] {K K' : ℕ} {noise noise' : Set V}
    (h : 𝒟.ProductPad ε K noise) (hε : ε ≤ ε') (hK : K ≤ K') (sub : noise ⊆ noise') : 𝒟.ProductPad ε' K' noise' := by
  obtain ⟨ρ, ν, small, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  have : 𝒟.Hides ε' (ρ.map fun P => Sum.elim P (0 : Fin d → V)) ν := by
    refine ((Pseudorandom.given (σ' := fun x => Sum.elim x.1 (0 : Fin d → V)) h).mono hε).of_eq ?_
    rw [← law_of_surjective (.mk' (fun (s : Fin K ⊕ Fin d → F2) k => s (.inl k)) fun _ _ => rfl) fun s => ⟨Sum.elim s 0, rfl⟩]
    same_law P s E
    simp [codeword_sumElim]
  exact ⟨_, ν, fun E hE => sub (small E hE), this.reindex finSumFinEquiv.symm⟩

/-- **Corollary 8.6.** It takes pads with `2 ^ (x a)` public families and relative inner dimension `2⁻ᵃ`. -/
theorem Hint.familyProductPad {M c x g n J : ℕ} (hint : 𝒟.Hint ε M ((M * 2 ^ (x * (2 * g))) ^ c / 2) (2 ^ (x * (2 * g))))
    (hx : 2 ≤ x) (hc : 2 ≤ c) (hg : 0 < g) (inputs : 2 * M ≤ 2 ^ g) (hn : 4 * c * x * g ≤ n)
    (pads : ∀ a, 2 * g ≤ a → a ≤ 4 * c * x * g → 𝒟.FamilyPad ε (2 ^ n) J (2 ^ n) (2 ^ (x * a)) (2 ^ (n - a)) (2 ^ (n - a))) :
    𝒟.ProductPad (V := Fin J → Mat (2 ^ n) (2 ^ n)) ((2 ^ (6 * c * x ^ 2 * g) : ℕ) * ε) (2 ^ (6 * c * x ^ 2 * g))
      (compression (2 ^ (n - g)) (2 ^ (n - g))) := by
  obtain ⟨y, hy⟩ : ∃ y, y = c * x * g := ⟨_, rfl⟩
  have cg : 2 * g ≤ c * g := Nat.mul_le_mul_right g hc
  have cgy : 2 * (c * g) ≤ y := by linarith [Nat.mul_le_mul_right (c * g) hx]
  have xy := Nat.mul_le_mul_right y hx
  rw [show 4 * c * x * g = 4 * y by rw [hy]; ring] at hn pads
  rw [show 6 * c * x ^ 2 * g = 6 * (x * y) by rw [hy]; ring]
  have input := pads (2 * g) le_rfl (by omega)
  have gate := pads (4 * y) (by omega) le_rfl
  rw [FamilyPad, ← products_compressionProduct] at input gate
  have labels : 2 * M * 2 ^ (x * (2 * g)) ≤ 2 ^ (g + x * (2 * g)) := pow_add 2 g _ ▸ Nat.mul_le_mul_right _ inputs
  have count : 2 * (M + 2 ^ (3 * y)) + 2 ^ (3 * y) * 2 ^ (x * (4 * y)) ≤ 2 ^ (6 * (x * y)) := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (show 3 * y + x * (4 * y) + 3 ≤ _ by linarith))
    have := Nat.pow_le_pow_right two_pos (show g ≤ 3 * y by omega)
    have := Nat.le_mul_of_pos_right (2 ^ (3 * y)) (Nat.two_pow_pos (x * (4 * y)))
    rw [pow_add, pow_add]
    omega
  refine (hint.productPad (G := 2 ^ (3 * y)) ?_ input gate).enlarge
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans
      (Nat.add_le_add_left (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) _)
      count)) input.nonneg) (by omega) ?_
  · calc _ ≤ (2 ^ (g + x * (2 * g))) ^ c + (2 ^ (g + x * (2 * g))) ^ c :=
          add_le_add ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (by omega)).trans labels) c))
            (labels.trans (Nat.le_self_pow (by omega) _))
      _ = 2 ^ (c * g + 2 * y + 1) := by rw [hy]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  · rw [← products_compressionProduct]
    refine products_mono _ ?_
    have first : 2 * M * 2 ^ (n - 2 * g) ≤ 2 ^ (n - g) :=
      (Nat.mul_le_mul_right _ inputs).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    have second : 2 ^ (3 * y) * 2 ^ (n - 4 * y) * 2 ≤ 2 ^ (n - g) := by
      rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
    rw [mul_assoc] at first
    omega

end PlainMinRank.Tests
