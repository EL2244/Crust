import Vrf.Vole.Aes.Main
import Vrf.Vole.AesHide.Witness.Premises
/-! # The premises hold together at nine trees, 112 bits and commitments of 136 bits -/
noncomputable section
namespace Vrf.Vole.Aes.Witness
open Classical Finset Equiv Cipher

abbrev P : Params := sample' 9 112 136
theorem ok : P.Ok := (premises_at 9 112 136 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
theorem shares : Shares P.G 9 112 := ⟨rfl, by decide⟩
/-- The set meets the count with both figures, its cut, keys, points and tables exist, and its proof reads the ciphers as the count asks. -/
theorem set_met : P.Ok ∧ Shares P.G 9 112 ∧ 136 ≤ P.c ∧ At 9 112 136 122.5 ∧ Holds P.G (2 ^ P.c) (2 ^ (122.5 : ℝ)) (2 ^ (-140 : ℝ)) ∧
    Level (cutAt 136) ∧ Fintype.card (Bits (Fin 136)) = 2 ^ 136 ∧ Nonempty (Slot P.G ↪ Blk) ∧
    Nonempty (Cipher.Pt P) ∧ Nonempty ((z : Cipher.Pt P) → z.Ans) ∧ Nonempty ((z : Z P) → V P z) ∧
    ∀ h ω σ, Ciphers (cutAt 136) (ops P) (tables P h ω) σ fun k => ω.1 (ω.2 σ (address ok k)) :=
  ⟨ok, shares, le_rfl, crate.1, crate.1 _ shares _ le_rfl, level_cutAt (by omega), by simp, ⟨address ok⟩, ⟨.salt ()⟩,
    inferInstance, inferInstance, ciphers_ops ok⟩
/-- The free parameters M = 24, x = 61, l = 9 and W = 2^123 meet the premises of the count, with an error below 2^-140. -/
theorem count_met : 0 < P.G.τ ∧ 24 < 1024 ∧ (∀ i, 2 ≤ 9 ∧ 9 ≤ P.G.n i ∧ P.G.n i < 128 ∧ 24 ≤ 61 ∧ 61 ≤ 512) ∧
    (∀ k, ((6 * 24 * 2 ^ (P.G.n k + 1) * ∏ i ∈ univ.erase k, usual 24 61 9 (P.G.n i + 1) : ℕ) : ℝ) ≤ 2 ^ 123) ∧
    err P.G (2 ^ 136 : ℕ) 24 (fun _ => 61) (fun _ => 9) ≤ 1 / 2 ^ 140 := by
  refine ⟨by decide, by decide, by decide, fun k => ?_, ?_⟩
  swap
  · have : ∑ i : Fin 9, wideQ 136 24 (Crt.depth 9 112 i - 1 + 1) + ∑ i : Fin 9, ∑ j with j < i,
        oddQ 136 24 61 9 (Crt.depth 9 112 i - 1 + 1) * oddQ 136 24 61 9 (Crt.depth 9 112 j - 1 + 1) ≤ 1 / 2 ^ 140 := by decide +kernel
    simp only [err, wide_cast, odd_cast]
    simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).2 this
  have : ∀ k : Fin 9, 6 * 24 * 2 ^ (Crt.depth 9 112 k - 1 + 1) * ∏ i ∈ univ.erase k, usual 24 61 9 (Crt.depth 9 112 i - 1 + 1) ≤ 2 ^ 123 := by
    decide +kernel
  exact_mod_cast this k

/-- The first tree, with 2^13 leaves, and its tables under the ciphers E. -/
abbrev F : Form Blk := form 13 (by omega)
abbrev tab (E : Slot P.G → Perm Blk) : Tab Blk (Bits (Fin 136)) := tabOf (cutAt 136) (0 : Fin 9) E
theorem tab_rand : Rand tab F.D (aes (2 ^ 136)).p (aes (2 ^ 136)).q 1024 := by
  have := rand (G := P.G) (cutAt 136) (level_cutAt (by omega)) (0 : Fin 9)
  rwa [show Fintype.card (Bits (Fin 136)) = 2 ^ 136 by simp, Nat.cast_pow, Nat.cast_ofNat] at this
/-- Independent permutations meet the premises of the facts, and the tree has nodes of heights 1, 2 and 3. -/
theorem facts_met : Rand tab F.D (aes (2 ^ 136)).p (aes (2 ^ 136)).q 1024 ∧ 0 ≤ (aes (2 ^ 136)).q ∧
    1 ≤ Fintype.card Blk * (aes (2 ^ 136)).p ∧
    F.At 1 (.replicate 12 true) ∧ F.At 2 (.replicate 11 true) ∧ F.At 3 (.replicate 10 true) :=
  ⟨tab_rand, by unfold aes; positivity, by rw [card_blk]; norm_num [aes], ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, rfl, by simp⟩
/-- Under some permutations the tree is ordinary and wide, for M = 24, x = 61 and blocks of 2^9 leaves. -/
theorem lemmaB_met : ∃ E, F.Ordinary (tab E) 24 61 9 ∧ F.Wide (tab E) 24 ∧ 2 ≤ 9 ∧ 9 < F.D ∧ 24 ≤ 61 ∧ 3 ≤ F.D := by
  have p0 : 0 ≤ (aes (2 ^ 136)).p := by norm_num [aes]
  have q0 : 0 ≤ (aes (2 ^ 136)).q := by unfold aes; positivity
  have o := pr_not_ordinary (M := 24) (x := 61) (l := 9) p0 q0 tab_rand (by omega) (by omega) (by omega)
  have e : Rates.mk (Fintype.card Blk) (Fintype.card (Bits (Fin 136))) (aes (2 ^ 136)).p (aes (2 ^ 136)).q = aes (2 ^ 136 : ℕ) := by
    rw [card_blk, show Fintype.card (Bits (Fin 136)) = 2 ^ 136 by simp]; simp only [aes, Nat.cast_pow, Nat.cast_ofNat]
  have w := pr_not_wide (M := 24) p0 q0 tab_rand (by omega)
  rw [e, odd_cast] at o; rw [e, wide_cast] at w
  have s : ((oddQ 136 24 61 9 F.D : ℚ) : ℝ) + wideQ 136 24 F.D < 1 := by
    exact_mod_cast (by decide +kernel : oddQ 136 24 61 9 13 + wideQ 136 24 13 < 1)
  obtain ⟨E, h⟩ : ∃ E, F.Ordinary (tab E) 24 61 9 ∧ F.Wide (tab E) 24 := by
    by_contra n
    exact (((pr_or (E := fun _ => True) fun E _ => not_and_or.1 (not_exists.1 n E)).trans (add_le_add o w)).trans_lt s).ne (by simp [pr])
  exact ⟨E, h.1, h.2, by omega, by decide, by omega, by decide⟩
end Vrf.Vole.Aes.Witness
