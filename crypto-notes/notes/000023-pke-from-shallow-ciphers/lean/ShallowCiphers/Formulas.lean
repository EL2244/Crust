import ShallowCiphers.Formulas.Density
import ShallowCiphers.Formulas.FromSecurity
import ShallowCiphers.Formulas.Minimax
import ShallowCiphers.Statements

/-! # The first requirement: pseudorandom formulas

A natural property tells shallow tables from random ones. Conversely, if no distribution of shallow tables looks random,
then the minimax theorem gives one test that works against all of them. That test is a property, though a large and
sparse one, and neither defect matters.

The equivalence also amplifies security. An advantage of 1/3 at any positive exponent is enough to exclude natural
properties, and so it gives formulas that are pseudorandom in the strong sense of Definition 2.3. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-! ## Proposition 8.4 -/

/-- **Size does not matter.** A property of size 2^(μ^c) on μ variables is a natural one on μ^(c + 1) variables. -/
theorem no_large_properties (none : ¬NaturalPropertiesExist) (c : ℕ) :
    ∃ d, ∀ᶠ μ in atTop, ¬PropertyExists μ (d * μ.log2) (2 ^ μ ^ c) (1 / 2) := by
  obtain ⟨d, none⟩ := not_naturalPropertiesExist_iff.1 none
  have logarithm : ∀ᶠ μ : ℕ in atTop, (μ ^ (c + 1)).log2 ≤ (c + 2) * μ.log2 := by growth
  refine ⟨d * (c + 2), ?_⟩
  filter_upwards [(tendsto_pow_atTop c.succ_ne_zero).eventually none, logarithm, eventually_ge_atTop 1]
    with μ none logarithm pos property
  exact none <| (property.more_variables (Nat.le_self_pow (by omega) μ)).mono
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left d logarithm)
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right pos (by omega))) le_rfl

/-- **Density does not matter.** Shifts by shallow tables raise a density of 2^-(μ^c) to 1/2. -/
theorem no_sparse_properties (none : ¬NaturalPropertiesExist) (c : ℕ) :
    ∃ d, ∀ᶠ μ in atTop, ¬PropertyExists μ (d * μ.log2) (2 ^ μ ^ c) (1 / 2 ^ μ ^ c) := by
  obtain ⟨d, none⟩ := no_large_properties none (c + 1)
  have large : ∀ᶠ μ : ℕ in atTop, (μ ^ c).log2 + 12 ≤ (c + 1) * μ.log2 ∧ 5 * μ ^ c + 2 ≤ μ ^ (c + 1) := by growth
  refine ⟨d + c + 4, ?_⟩
  filter_upwards [none, large] with μ none ⟨logarithm, room⟩ property
  have dense := PropertyExists.raise_density (e := d * μ.log2 + (3 * μ.log2 + 8)) (J := μ ^ c)
    (property.mono (by linarith) le_rfl le_rfl) (Nat.le_add_left ..)
  refine none (dense.mono (Nat.le_add_right ..) ?_ le_rfl)
  calc _ ≤ 2 ^ (4 * μ ^ c) * (4 * 2 ^ μ ^ c) := Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos (μ ^ c); omega)
    _ = 2 ^ (5 * μ ^ c + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos room

/-- **Proposition 8.4.** -/
theorem formulas_iff_no_natural_properties : Statements.FormulasIffNoNaturalProperties := by
  refine ⟨no_natural_properties, fun none c => ?_⟩
  obtain ⟨d, none⟩ := no_sparse_properties none (c + 2)
  refine ⟨d, ?_⟩
  filter_upwards [none, eventually_ge_atTop 8] with μ none large
  have le : μ ≤ μ ^ (c + 1) := Nat.le_self_pow c.succ_ne_zero μ
  have room : 5 * μ ^ (c + 1) ≤ μ ^ (c + 2) := pow_succ' μ (c + 1) ▸ Nat.mul_le_mul_right _ (by omega)
  have random : CanLookRandom μ (HasDepth · (d * μ.log2)) (2 ^ μ ^ (c + 1)) (1 / 2 ^ μ ^ (c + 1)) := by
    by_contra told
    have property : PropertyExists μ (d * μ.log2) _ _ :=
      exists_property_of_not_canLookRandom ⟨_, .const 0⟩ (large.trans le) le told
    exact none <| property.mono le_rfl (Nat.pow_le_pow_right two_pos room)
      (one_div_pow_le_one_div_pow_of_le one_le_two (by omega))
  have level : μ ^ c ≤ μ ^ (c + 1) := Nat.pow_le_pow_right (by omega) c.le_succ
  exact random.mono (fun _ => id) (Nat.pow_le_pow_right two_pos level) (one_div_pow_le_one_div_pow_of_le one_le_two level)

/-! ## Lemma 8.6: the argument of Razborov and Rudich -/

theorem secure_functions_give_formulas : Statements.SecureFunctionsGiveFormulas := by
  intro c s pos secure
  obtain ⟨k, k_pos, d, lengths⟩ := exists_block_length pos c
  refine formulas_iff_no_natural_properties.2
    (no_natural_properties_of_canLookRandom (d := d) (ε := 1 / 3) (by norm_num) ?_)
  filter_upwards [lengths, (tendsto_pow_atTop k_pos).eventually secure] with μ lengths secure
  obtain ⟨room, size, depth⟩ := lengths (μ ^ k) le_rfl (by omega)
  exact (secure.fewer_variables (by omega)).mono (fun _ shallow => shallow.mono depth) size le_rfl

theorem secure_ciphers_give_formulas : Statements.SecureCiphersGiveFormulas := by
  rintro E s ⟨c, shallow⟩ pos secure
  obtain ⟨k, k_pos, d, lengths⟩ := exists_block_length pos c
  obtain ⟨N, cipher⟩ := eventually_atTop.1 (shallow.and secure)
  refine formulas_iff_no_natural_properties.2
    (no_natural_properties_of_canLookRandom (d := d) (ε := 1 / 3 + 1 / 16) (by norm_num) ?_)
  filter_upwards [lengths, (tendsto_pow_atTop k_pos).eventually (E.enough_lengths.and (eventually_ge_atTop N))]
    with μ lengths ⟨⟨n, member, lower, upper⟩, large⟩
  obtain ⟨room, size, depth⟩ := lengths n lower upper
  obtain ⟨shallow, secure⟩ := cipher n (large.trans lower)
  obtain ⟨keys, secure⟩ := secure member
  exact (canLookRandom_of_cipher room (shallow member) secure).mono (fun _ shallow => shallow.mono depth) size le_rfl

end ShallowCiphers
