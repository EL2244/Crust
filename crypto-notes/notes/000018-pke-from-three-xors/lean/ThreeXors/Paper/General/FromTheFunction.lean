import ThreeXors.Paper.General.Statements
import ThreeXors.Paper.General.MakingPads
import ThreeXors.Paper.General.Translation.Generators
import ThreeXors.Paper.General.Translation.Loss
import ThreeXors.Paper.General.Translation.Shallow
import ThreeXors.ThreeObjects.MatrixAndFunction.NarrowWeakFunction

/-! # Goldreich's function gives the hypothesis

    one-wayness ─┬→ local generator ─┬→ lookup matrix ─→ pads
                 │                   └→ shallow weak pseudorandom function
                 └→ hard hint problem

The generator has to stretch 2^z bits to more than 2^(U z), so its number of lookups is a power of U, and its depth is
a multiple of log U. Since a matrix gives pads even with so many lookups, every large enough ω will do. -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography

/-- **Local generators give a lookup matrix and a shallow function.** The mathematics is in `ThreeObjects`: compose the
generator with itself, and add independent copies. -/
theorem generators_give_matrix : GeneratorsGiveMatrix := by
  intro k d hd
  obtain ⟨x, hx, compose⟩ := Pke.LookupMatrices.locality_gives_narrow_function k d hd
  refine ⟨x, by omega, fun e c => ?_⟩
  obtain ⟨c', translate⟩ := exists_hasLocalGenerator k d c
  obtain ⟨F, compose⟩ := compose e c'
  use F
  filter_upwards [eventually_atTop.2 compose, eventually_gt_atTop 0] with z compose pos n long L ratio room generators
  obtain ⟨⟨K, few, matrix⟩, D, shallow, function⟩ := compose n L long ratio room fun v low high =>
    translate (pos.trans_le low) (mod_cast generators v ⟨low, high⟩)
  replace function := function.deep shallow
  exact ⟨⟨K, few, lookupMatrixExists_of_hasLookupMatrix matrix⟩, shallow_of_hasWeakPrf function,
    shallow_of_hasWeakPrf (function.wide (Nat.mul_le_mul_right z (hx.trans (Nat.le_mul_of_pos_right x e.succ_pos))))⟩

/-- U is a positive power of ω. -/
theorem Setting.two_pow_le_U {κ c₀ : ℕ} (s : Setting κ c₀) : 2 ^ s.j ≤ s.U := by
  refine Nat.le_self_pow ?_ _
  rw [exponent]
  cases segments κ <;> simp [-Function.iterate_succ, Function.iterate_succ_apply']

/-- **The cycle of constants closes.** Take the matrix for the ratio 2^e = 8U, and make pads from it. -/
theorem generators_give_pads : GeneratorsGivePads := by
  intro k d hd
  obtain ⟨x, hx, compose⟩ := generators_give_matrix k d hd
  refine ⟨x, fun κ hκ c₀ => (matrix_gives_pads κ hκ c₀ x hx).mono ?_⟩
  rintro _ ⟨s, rfl, depth, pads⟩
  refine ⟨s, rfl, depth, fun c => ?_⟩
  obtain ⟨e, ratio, depth⟩ : ∃ e, 2 ^ e = 8 * s.U ∧ s.W = x * (e + 1) :=
    ⟨exponent κ * s.j + 3, by rw [Setting.U]; ring, depth⟩
  obtain ⟨F, compose⟩ := compose e c
  refine ⟨16 * (F + 1), by positivity, ?_⟩
  filter_upwards [compose, pads, eventually_ge_atTop 3] with z compose pads large L
  intro n room generators
  have spare : (s.tree z).u ≤ n := Nat.mul_le_mul_right z s.two_pow_le_U
  have long : z ≤ n := (Nat.le_mul_of_pos_left z s.j.two_pow_pos).trans spare
  -- Ask for n more bits of security, of which the pads use u.
  obtain ⟨⟨K, few, matrix⟩, -, function⟩ := compose n long (L + n) (by rw [ratio, mul_assoc]; omega)
    (by linarith [(F * L).zero_le]) fun v ⟨low, high⟩ => by
      have generator := (generators v ⟨low, by omega⟩).mono (S' := 2 ^ (F * (L + n + n)))
        (Nat.pow_le_pow_right two_pos (by linarith [(F * L).zero_le, (F * n).zero_le, L.zero_le]))
      exact_mod_cast depth ▸ generator
  rw [← depth] at function
  exact ⟨pads K (by rwa [← ratio, ← pow_mul']) L (matrix.mono (by omega)), function.mono
    (Nat.pow_le_pow_right two_pos (L.le_add_right n)) (one_div_pow_le_one_div_pow_of_le one_le_two (L.le_add_right n))⟩

/-- **A local generator and a hard hint problem give the hypothesis,** since both levels absorb the loss. -/
theorem local_generators_give_hypothesis : LocalGeneratorsGiveHypothesis := by
  intro κ hκ c₀ k d hd
  obtain ⟨x, settings⟩ := generators_give_pads k d hd
  obtain ⟨_, s, -, -, serves⟩ := (settings κ hκ c₀).exists
  refine ⟨s, fun level either ⟨c, generators⟩ hints => ?_⟩
  obtain ⟨F, pos, serves⟩ := serves c
  have hU : 0 < s.U := s.j.two_pow_pos.trans_le s.two_pow_le_U
  refine at_level_of_linear_loss either generators hints (F * s.U)
    (fun v L => LocalGeneratorAt k d c v (2 ^ L) (1 / s.W) ∧ HintIsHardAt (2 ^ v) (2 ^ L)) ?inBits ?oneScale
  case inBits =>
    intro allowed generators hints
    filter_upwards [generators, hints] with v ⟨_, _, generator, above⟩ ⟨_, _, hard, above'⟩ L small
    exact ⟨LocalGeneratorAt.mono (generator v rfl) (above L small),
      HintIsHardAt.mono (hard v rfl) L.two_pow_pos (above' L small)⟩
  case oneScale =>
    filter_upwards [serves] with z serves L room assumed S
    have loss : F * (L + s.U * z) ≤ F * s.U * (L + z) := by linarith [Nat.le_mul_of_pos_right (F * L) hU]
    obtain ⟨pads, shallow⟩ := serves L (loss.trans room) fun v between =>
      (assumed v between.1).1.mono (Nat.pow_le_pow_right two_pos loss)
    have hint := (assumed ((s.W + 1) * z) (Nat.le_mul_of_pos_left z s.W.succ_pos)).2.mono L.two_pow_pos
      (Nat.pow_le_pow_right two_pos (((L.le_add_right _).trans (Nat.le_mul_of_pos_left _ pos)).trans loss))
    rw [Nat.log_pow one_lt_two]
    exact Setting.Hypothesis.mono ⟨mod_cast pads, mod_cast shallow, hint⟩

open InFull AnyPredicate in
/-- Corollary 15.5(a), with the new locality and stretch chosen before the predicate: the sum of 60 d copies of P is
pseudorandom at the stretch 1 + 1/(4 d). -/
theorem sum_of_copies_is_pseudorandom (k : ℕ) {m : ℕ → ℕ} (stretch : PolynomialStretch m) :
    ∃ k' d, 0 < d ∧ ∀ P : ThreeXors.Bits (Fin k) → Fin 2, ThreeXors.IsBalanced P →
      ∃ P' : ThreeXors.Bits (Fin k') → Fin 2, ∀ e, 0 < e →
        ((∀ j, GoldreichIsOneWay P m (polynomialSize j)) → ∀ j, GoldreichPseudorandom P' d e (polynomialSize j)) ∧
        ∀ s, 0 < s → GoldreichIsOneWay P m (subexponentialSize s) →
          GoldreichPseudorandom P' d e (subexponentialSize (2 * s)) := by
  obtain ⟨d, α, N₀, hd, stretch⟩ := stretch
  obtain ⟨C, reduction⟩ := sums_pseudorandom
    (hidden_key_gives_pseudorandom_sums bias_bounds votes_recover_key candidate_has_small_circuit) sorting_by_blocks α
  refine ⟨60 * d * k, 4 * d, by omega, fun P balanced => ?_⟩
  obtain ⟨P', onePredicate⟩ := sum_is_one_predicate k (60 * d) P
  refine ⟨P', fun e he => ?_⟩
  obtain ⟨N₁, reduction⟩ := reduction k d e hd he
  refine impliesInBothCases_of_polynomial_loss (T := GoldreichIsOneWay P m) C fun L L' ⟨N₂, absorbs⟩ ⟨N₃, oneWay⟩ => ?_
  refine pseudorandom_to_strings _ _ e P' L' ⟨N₀ + N₁ + N₂ + N₃, fun u large j allowed => onePredicate _ _ _ _ ?_⟩
  obtain ⟨many, few⟩ := stretch (u + (e + 5)) (by omega)
  have hardToInvert := oneWay (u + (e + 5)) (by omega) _ (absorbs u (by omega) j allowed _ (by omega))
  exact reduction u (by omega) P j _ (balanced_from_counting k P balanced) many few
    (one_way_from_strings_at hardToInvert)

/-- **So does one-wayness,** which gives a hard hint problem and a local generator for any constant advantage. -/
theorem one_wayness_gives_hypothesis : OneWaynessGivesHypothesis := by
  intro κ hκ c₀ k M stretch
  obtain ⟨k', d, hd, sums⟩ := sum_of_copies_is_pseudorandom k stretch.at_powers_of_two
  obtain ⟨s, serves⟩ := local_generators_give_hypothesis κ hκ c₀ k' d hd
  refine ⟨s, fun P balanced level either hard => ?_⟩
  obtain ⟨(P' : Str k' → F2), pseudorandom⟩ := sums P ((Bridges.isBalanced_iff P).2 balanced)
  obtain ⟨_, _, _, -, gives⟩ := one_wayness_gives_other_assumptions balanced stretch
  refine serves level either ?_ (gives 1 one_pos level either hard).2.2
  rcases either with rfl | rfl
  · exact ⟨0, UpTo.polynomially fun a => generators_of_strings
      ((pseudorandom s.W s.large.1).1 (fun a => HardToInvert.on_strings (above_polynomialSize hard a)) a) le_rfl⟩
  · obtain ⟨r, pos, hard⟩ := above_subexponentialSize hard
    exact ⟨0, (generators_of_strings ((pseudorandom s.W s.large.1).2 r pos (HardToInvert.on_strings hard))
      le_rfl).subexponentially (by omega)⟩

end ThreeXors.Paper
