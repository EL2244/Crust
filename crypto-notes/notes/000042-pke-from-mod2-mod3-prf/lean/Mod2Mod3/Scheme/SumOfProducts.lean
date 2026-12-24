import BlockCiphers.SumsOfProducts
import Mod2Mod3.Scheme.Layered
import Mod2Mod3.Scheme.Lookups

/-! # Sums of products, from low depth

By the normal form of the paper on sums of products (note 000161; Fact 11.9 here), a layered function is a sum of few products in which each
factor sees the input only through a few parities. These parities are the pointers. The factors may depend on the key in any
way, and that is why a long key does no harm. -/

namespace Mod2Mod3
open Pke Filter Function

private theorem lowExp_ceil_rpow {α : ℝ} (nonneg : 0 ≤ α) : LowExp (fun n => ⌈(n : ℝ) ^ α⌉₊) α :=
  (lowExp_floor_rpow nonneg).of_le (.of_forall fun _ => Nat.floor_le_ceil _)

/-- A layered function of n input bits is a sum of products with about n^(1/12) pointers of n^s₀ bits, for some s₀ < 1. -/
theorem sumOfProducts_of_layered (r c : ℕ) : ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {ι : Type} [Fintype ι] {p : ℕ} {F : (ι → F2) → V p → F2}, Fintype.card ι ≤ n ^ c → p ≤ n →
      InClass (uncurry F) r c n → SumOfProducts F ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊ ⌊(n : ℝ) ^ s₀⌋₊ := by
  obtain ⟨e, K₀, e_pos, normalForm⟩ := BlockCiphers.SumsOfProducts.normal_form r (12 * c + 13)
  have e_pos' : (0 : ℝ) < e := Nat.cast_pos.2 e_pos
  have c_nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  -- The pointers have at most n^(1 - 1/12e) < n^s₁ bits, and the step from s₁ to s₀ absorbs the small factors.
  obtain ⟨s₁, above, s₁_lt⟩ := exists_between (max_lt (show (11 / 12 : ℝ) < 1 by norm_num)
    (show ((e : ℝ) - 1 / 12) / e < 1 by rw [div_lt_one e_pos']; linarith))
  rw [max_lt_iff, div_lt_iff₀ e_pos'] at above
  obtain ⟨s₁_gt, saving⟩ := above
  obtain ⟨s₀, s₀_gt, s₀_lt⟩ := exists_between s₁_lt
  refine ⟨s₀, by linarith, s₀_lt, ?_⟩
  have K_upper := upExp_ceil_rpow (show (0 : ℝ) ≤ 1 / 12 by norm_num)
  have K_lower := lowExp_ceil_rpow (show (0 : ℝ) ≤ 1 / 12 by norm_num)
  have σ_upper := upExp_floor_rpow (show 0 ≤ s₁ by linarith)
  have σ_lower := lowExp_floor_rpow (show 0 ≤ s₁ by linarith)
  have b_lower := lowExp_floor_rpow (show 0 ≤ s₀ by linarith)
  filter_upwards [(UpExp.const K₀).eventually_le K_lower (by norm_num), K_upper.eventually_le LowExp.id (by norm_num),
    UpExp.id.eventually_le (K_lower.pow (12 * c + 13)) (by push_cast; linarith),
    (UpExp.id.pow c).eventually_le (K_lower.pow (12 * c + 13)) (by push_cast; linarith),
    (UpExp.id.pow e).eventually_lt ((σ_lower.pow e).mul K_lower) (by linarith),
    (K_upper.pow 2).eventually_le b_lower (by push_cast; linarith), (σ_upper.const_mul 5).eventually_le b_lower s₀_gt,
    UpExp.id.eventually_le_two_pow σ_lower (by linarith), eventually_ge_atTop 2]
    with n K_large K_le n_le width saving terms small n_small two_le ι _ p F keyLength inputLength layered
  unfold InClass at layered
  generalize ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊ = K at *
  generalize ⌊(n : ℝ) ^ s₁⌋₊ = σ' at *
  generalize ⌊(n : ℝ) ^ s₀⌋₊ = b at *
  obtain ⟨σ, short, view, normalForm⟩ := normalForm K K_large n K_le n_le
  replace short : σ ≤ σ' := not_lt.1 fun lt =>
    not_le.2 saving ((Nat.mul_le_mul_right K (Nat.pow_le_pow_left lt.le e)).trans short)
  -- The input, padded to n bits, is the first argument of the normal form, and the key is the second.
  have number := Fintype.equivFin ι
  have reorder : IsProj fun xk : V n × V (Fintype.card ι) =>
      (fun i => xk.2 (number i), fun i : Fin p => xk.1 (i.castLE inputLength)) := by fun_prop
  obtain ⟨χ, -, form, -⟩ :=
    normalForm _ (keyLength.trans width) _ ((layered.comp_affine reorder.isAffine).mono le_rfl width le_rfl)
  let pad (x : V p) : V n := extend (Fin.castLE inputLength) x 0
  refine ⟨V (K ^ 2), V σ, inferInstance, inferInstance, fun k t => χ t.1 t.2.1 (t.2.2, fun i => k (number.symm i)),
    fun x _ a => view a (pad x), by simpa using Nat.pow_le_pow_right two_pos terms,
    by simpa using Nat.pow_le_pow_right two_pos (show σ ≤ b by omega), fun _ a T => ?_, fun k x => ?_⟩
  · have padding : IsProj pad := .extend _ .id (.const _)
    refine (((HasCirc.table T).comp (IsProj.id.isAffine.linearMap (view a)).hasCirc).comp_proj padding).mono
      (le_trans ?_ (Nat.pow_le_pow_right two_pos small))
    have entries := Nat.pow_le_pow_right two_pos short
    have σ_le := Nat.lt_two_pow_self.le.trans entries
    have two := two_le.trans n_small
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, len_fun, len_F2, pow_mul']
    generalize 2 ^ σ' = M at entries σ_le two n_small ⊢
    monomial_bound two
  · refine Eq.trans ?_ (form (pad x) fun i => k (number.symm i))
    simp only [pad, (Fin.castLE_injective inputLength).extend_apply, Equiv.symm_apply_apply]
    rfl

end Mod2Mod3
