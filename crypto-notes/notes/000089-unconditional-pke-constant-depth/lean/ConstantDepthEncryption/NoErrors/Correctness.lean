import ConstantDepthEncryption.Background.Schemes
import ConstantDepthEncryption.NoErrors.Construction

/-!
# Decryption never errs (the first half of Lemma 8.3)

All the claims that Alice selects are true, so she sees the shares at the ends of her paths. A 1 always reaches one of them. A
0 can turn into a 1 only where one of her guesses misfires, and the caps at her guesses add up to less than the number of
executions.
-/

noncomputable section

namespace ConstantDepthEncryption

open Finset

variable {F : Type} [Field F] [Fintype F] {l : Level F} {L : List (Level F)} {m : ℕ} {β : ℝ}

theorem mem_support_prepareAll {X : Fin m → Sharings (l :: L)} (mem : X ∈ (prepareAll m (l :: L)).support) (h : l.Mask) :
    (fun ρ => (X ρ h).1) ∈ (dealer l.length l.α l.points m).support ∧
      ∀ x, (fun ρ => (X ρ h).2 x) ∈ (prepareAll m L).support := by
  rw [prepareAll] at mem
  obtain ⟨X, drawn, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨here, below⟩ := Law.mem_support_prod.1 (Law.mem_support_pi.1 drawn h)
  exact ⟨here, Law.mem_support_pi.1 below⟩

/-- In every execution, a 1 reaches the end of a selected path. -/
theorem one_arrives (fits : Fits L m β) {X : Fin m → Sharings L} (mem : X ∈ (prepareAll m L).support) (T : KeyTree L)
    (ρ : Fin m) : ∃ u, Selects L T u ∧ share L true (X ρ) u = true := by
  induction L with
  | nil => exact ⟨(), trivial, rfl⟩
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨here, below⟩ := mem_support_prepareAll mem τ
    obtain ⟨x, one⟩ := dealer_one fits.root here ρ
    obtain ⟨u, selected, arrives⟩ := ih fits.tail (below x) (T x)
    exact ⟨(τ, x, u), ⟨rfl, selected⟩, by rw [share, one, arrives]⟩

/-- Outside the executions that are marked at one of Alice's guesses, all her shares of a 0 are 0. -/
theorem zero_stays (fits : Fits L m β) {X : Fin m → Sharings L} (mem : X ∈ (prepareAll m L).support) (T : KeyTree L) :
    ∃ spoiled : Finset (Fin m), #spoiled ≤ 256 * m * misfireRate L ∧
      ∀ ρ ∉ spoiled, ∀ u, Selects L T u → share L false (X ρ) u = false := by
  induction L with
  | nil => exact ⟨∅, by simp [misfireRate], fun _ _ _ _ => rfl⟩
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨here, below⟩ := mem_support_prepareAll mem τ
    obtain ⟨marked, capped, quiet⟩ := dealer_misfires fits.root here
    have cap : (#marked : ℝ) ≤ 256 * m * l.α := by
      have large := fits.root.β_large.trans fits.root.many_executions
      linarith [Nat.ceil_lt_add_one (a := 128 * m * l.α) (by linarith), (Nat.cast_le (α := ℝ)).2 capped]
    choose spoiled few clean using fun x => ih fits.tail (below x) (T x)
    refine ⟨marked ∪ univ.biUnion spoiled, ?_, ?_⟩
    · calc (#(marked ∪ univ.biUnion spoiled) : ℝ) ≤ #marked + ∑ x, (#(spoiled x) : ℝ) := by
            exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
        _ ≤ 256 * m * l.α + ∑ _x : l.points, 256 * m * misfireRate L := add_le_add cap (sum_le_sum fun x _ => few x)
        _ = _ := by rw [misfireRate, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]; ring
    · rintro ρ good ⟨h, x, u⟩ ⟨rfl, selected⟩
      simp only [mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists] at good
      rw [share, quiet ρ good.1 x, clean x ρ (good.2 x) u selected]

/-- Alice sees the shares at the ends of her paths. -/
theorem decrypt_ciphertext {F : Type} [Field F] {L : List (Level F)} (T : KeyTree L) (b : Bool) (X : Sharings L) :
    decrypt L T (ciphertext L (publicKey L 1 T) b X) = true ↔ ∃ u, Selects L T u ∧ share L b X u = true := by
  simp only [decrypt, decide_eq_true_eq]
  exact exists_congr fun u => and_congr_right fun selected => by simp [ciphertext, publicKey, truthValues, selected.claimed_eq]

/-- **The scheme decrypts correctly for all values of the coins.** -/
theorem error_free_correct (fits : Fits L m β) (rare : 256 * misfireRate L < 1) : (errorFreeScheme L m).Correct 0 := by
  refine correct_zero_iff.2 fun b _ generated _ encrypted => congrArg some ?_
  obtain ⟨T, -, rfl⟩ := Law.mem_support_map.1 generated
  obtain ⟨X, mem, rfl⟩ := Law.mem_support_map.1 encrypted
  cases b with
  | true => exact decide_eq_true fun ρ => (decrypt_ciphertext ..).2 (one_arrives fits mem T ρ)
  | false =>
    obtain ⟨spoiled, few, clean⟩ := zero_stays fits mem T
    have pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.zero_lt_of_lt fits.height_le)
    obtain ⟨ρ, good⟩ : ∃ ρ, ρ ∉ spoiled := not_forall.1 fun all => by
      rw [eq_univ_of_forall all, card_univ, Fintype.card_fin] at few
      linarith [mul_lt_mul_of_pos_left rare pos]
    refine decide_eq_false fun all => ?_
    obtain ⟨u, selected, one⟩ := (decrypt_ciphertext ..).1 (all ρ)
    simp [clean ρ good u selected] at one

end ConstantDepthEncryption
