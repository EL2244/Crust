import Vrf.Ring.Proof.Prf
/-! # Witnesses for the weak PRF game: distinguishers that win it -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Finset Vrf.Ideal
open scoped ENNReal
variable {W₀ : Ideal.World} {A B K : Type} [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] {U : ℕ}

/-- The call of the inverse permutation. -/
def backCall (y : B) : (ideal W₀ A B).Z := .inl (.inr (.inr y))
/-- Inverts one value and tests whether the input differs from the hashed point by an image of `in`. -/
def invert (i : K →+ B) (p : Fin U × A) : PrfAdv (ideal W₀ A B) U A B :=
  .ask (.inr p) fun v : B => .ask (.inl (backCall v)) fun x : B => .ask (.inl (hashCall p.2)) fun h : B =>
    .ret (x - h ∈ i.range)
/-- Guesses the key `k` and tests it against one value. -/
def keyGuess (i o : K →+ B) (k : K) (p : Fin U × A) : PrfAdv (ideal W₀ A B) U A B :=
  .ask (.inr p) fun v : B => .ask (.inl (hashCall p.2)) fun h : B => .ask (.inl (permCall (h + i k))) fun y : B =>
    .ret (v = y + o k)
omit [Fintype K] in
theorem invert_calls (i : K →+ B) (p : Fin U × A) : (invert (W₀ := W₀) i p).Calls countedOr 3 :=
  ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩
omit [Fintype K] in
theorem guess_calls (i o : K →+ B) (k : K) (p : Fin U × A) : (keyGuess (W₀ := W₀) i o k p).Calls countedOr 3 :=
  ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩

/-- Without the key at the output, one inverse call wins with advantage `1 - |K| / |B|`. -/
theorem invert_wins (i : K →+ B) (hi : Injective i) (p : Fin U × A) :
    1 - (Fintype.card K : ℝ) / Fintype.card B ≤ prf (mode i 0) (invert (W₀ := W₀) i p) := by
  have r : prfReal (mode i 0) (invert (W₀ := W₀) i p) = 1 := by
    rw [prfReal_eq, mean_congr _ (g' := fun _ => 1) fun ω _ => (mean_congr _ (g' := fun _ => 1) fun k _ => ?_).trans
      (mean_const _ _), mean_const, ENNReal.toReal_one]
    refine (mean_pure _ _).trans (ind_pos ⟨k p.1, ?_⟩)
    change _ = ω.1.2.symm (ω.1.2 (ω.1.1 p.2 + i (k p.1)) + 0) - ω.1.1 p.2
    simp
  have d : prfIdeal (invert (W₀ := W₀) i p) ≤ (Fintype.card K : ℝ) / Fintype.card B := by
    have cK : Nat.card i.range = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card]; exact (Nat.card_congr (Equiv.ofInjective i hi)).symm
    have : Finite (cls i).range := Set.finite_range _
    rw [prfIdeal_eq, ← cK, ← card_cls, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
    refine ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.card_pos.ne')) (mean_le _ fun ω _ => ?_)
    change mean _ (fun f : Fin U × A → B => mean (PMF.pure (ω.1.2.symm (f p) - ω.1.1 p.2 ∈ i.range)) ind) ≤ _
    rw [mean_table_update p]
    simp only [mean_pure, update_self, mean_const]
    rw [← mean_unif_equiv (ω.1.2 : Equiv.Perm B)]
    refine le_trans (mean_ind_mono _ fun x _ h => ?_) (hom_hits (cls i) (cls i (ω.1.1 p.2)))
    rw [Equiv.symm_apply_apply] at h
    rw [← sub_eq_zero, ← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).2 h
  rw [prf, r]; exact le_trans (by linarith) (le_abs_self _)

/-- Against the true mode, one guess at the key wins with advantage `1 / |K| - 1 / |B|`. -/
theorem key_guess_wins (i o : K →+ B) (k : K) (p : Fin U × A) :
    (Fintype.card K : ℝ)⁻¹ - (Fintype.card B : ℝ)⁻¹ ≤ prf (mode i o) (keyGuess (W₀ := W₀) i o k p) := by
  have r : (Fintype.card K : ℝ)⁻¹ ≤ prfReal (mode i o) (keyGuess (W₀ := W₀) i o k p) := by
    rw [prfReal_eq, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ ind_le_one)
      (le_mean _ fun ω _ => ?_)
    change _ ≤ mean _ fun κ : Fin U → K => mean (PMF.pure
      (ω.1.2 (ω.1.1 p.2 + i (κ p.1)) + o (κ p.1) = ω.1.2 (ω.1.1 p.2 + i k) + o k)) ind
    rw [mean_table_update p.1, ← mean_unif_eq k]
    simp only [mean_pure, update_self, mean_const]
    exact mean_ind_mono _ fun v _ h => by rw [h]
  have d : prfIdeal (keyGuess (W₀ := W₀) i o k p) = (Fintype.card B : ℝ)⁻¹ := by
    rw [prfIdeal_eq, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
    refine congrArg _ ((mean_congr _ fun ω _ => ?_).trans (mean_const _ _))
    change mean _ (fun f : Fin U × A → B => mean (PMF.pure (f p = ω.1.2 (ω.1.1 p.2 + i k) + o k)) ind) = _
    rw [mean_table_update p]
    simp only [mean_pure, update_self, mean_const, mean_unif_eq]
  rw [prf, d]; exact le_trans (by linarith) (le_abs_self _)

set_option exponentiation.threshold 320 in
/-- At the page's sizes, a mode with `out = 0` loses with advantage `1 - 2^-160` to three calls. -/
theorem invert_wins_ascon (i : K →+ B) (hB : Fintype.card B = 2 ^ 320) (hK : Fintype.card K = 2 ^ 160) (hi : Injective i)
    (p : Fin U × A) :
    1 - 1 / 2 ^ 160 ≤ prf (mode i 0) (invert (W₀ := W₀) i p) := by
  refine le_trans (le_of_eq ?_) (invert_wins i hi p)
  rw [hB, hK]; norm_num

set_option exponentiation.threshold 320 in
/-- The premises of `IdealPrfAscon` hold together. -/
theorem ascon_premises : ∃ i o : Bits 128 × Bits 32 →+ (Bits 128 × Bits 32) × Bits 160,
    Fintype.card ((Bits 128 × Bits 32) × Bits 160) = 2 ^ 320 ∧ Fintype.card (Bits 128 × Bits 32) = 2 ^ 160 ∧
    Injective i ∧ Nat.card o.ker = 2 ^ 32 := by
  refine ⟨.inl _ _, (AddMonoidHom.inl _ _).comp ((AddMonoidHom.inl _ _).comp (.fst _ _)), ?_, ?_,
    fun _ _ h => congrArg Prod.fst h, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, ← pow_add]
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, ← pow_add]
  · refine (Nat.card_congr (β := Bits 32) ⟨fun k => k.1.2, fun b => ⟨(0, b), rfl⟩, fun k => ?_, fun _ => rfl⟩).trans (by simp)
    exact Subtype.ext (Prod.ext (congrArg (·.1.1) k.2).symm rfl)

end Vrf.Ring.Witness
