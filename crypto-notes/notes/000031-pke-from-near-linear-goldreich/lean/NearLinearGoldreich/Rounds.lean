import NearLinearGoldreich.Rounds.Errors
import NearLinearGoldreich.Rounds.Matrix
import NearLinearGoldreich.Rounds.ShapeSplits
import NearLinearGoldreich.Rounds.WideFamilies

/-! # The rounds (Section 9)

A generator on a grid (`Rounds/Grid`) is a sum of products whose factors ignore disjoint sets (`Rounds/Expansion`). So it is one
lookup plus a simple matrix (`Rounds/OneRound`). The matrix that is looked up can be replaced by the next round
(`Rounds/OneTimePad`), and the simple matrices of the rounds add (`Rounds/Shape`). The result is a pseudorandom matrix that is a copy
of a short seed plus a simple matrix (`Rounds/AllRounds`, `Rounds/Matrix`). Its entries are then rearranged into an array of tables
(`Rounds/Placement`) in which every summand splits (`Rounds/ShapeSplits`, `Rounds/Errors`). -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Filter Finset Pke Rounds

/-- **Proposition 6.11.** Noisy parities give pseudorandom arrays that split. The exponent c does not depend on g. -/
theorem split_of_parities : ∃ c, ∀ g, 12 ≤ g → Parities (2 * g) → AtAllLevels (Split c g) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c₁, placement⟩ := exists_placement
  obtain ⟨c₂, matrix⟩ := exists_shapedMatrix
  refine ⟨2 * (c₂ + 3) * (5 * (c₁ + 1)), fun g hg parities A => ?_⟩
  have room : ∀ᶠ z : ℕ in atTop, 9 * z ^ g + z ^ A + 5 ≤ 2 ^ z := by growth
  filter_upwards [matrix g (by omega) parities A, room, eventually_ge_atTop 12] with z matrix room hz Y G wide
  replace room := room.trans (pow (Nat.le_self_pow (n := 4) (by decide) z))
  have large : 64 ≤ z ^ 6 := Nat.pow_le_pow_left (show 2 ≤ z by omega) 6
  have short : z ^ 6 ≤ z ^ g := Nat.pow_le_pow_right (by omega) (by omega)
  have forErrors := wide.for_errors large (u := z ^ 4) (Nat.pow_le_pow_right (by omega) (by decide))
  have nonempty (i) : 0 < #(G i).set := lt_of_lt_of_le (by omega) ((forErrors i).trans (wide.few i))
  have columns (i) : (G i).columns ≤ z ^ g := (wide.few i).trans (by simpa using card_le_univ (G i).set)
  have entries : Fintype.card (V (4 * z ^ 6)) * Fintype.card (V (4 * z ^ 6)) ≤ 2 ^ (8 * z ^ 6) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add]
    exact pow (by omega)
  obtain ⟨N₁, hN⟩ : ∃ N₁, N₁ = z ^ 6 + #Y + #(G 0).set := ⟨_, rfl⟩
  have hB := congrArg (· ^ 2) hN
  have forShort := wide.for_short_blocks large (B := N₁ ^ 2) hB
  have forSeed := wide.for_seed large (B := N₁ ^ 2) hB
  -- The matrix, with B = N₁² and errors of probability 2^(-8 N₁) in each round.
  obtain ⟨M⟩ := matrix (N₁ ^ 2) (8 * N₁) #(G 4).set #(G 5).set ((V (4 * z ^ 6) × V (4 * z ^ 6)) × V (z ^ g) × V (z ^ g)) (by omega)
    (calc _ = N₁ * (1536 * z ^ 3) := by ring
      _ ≤ N₁ * N₁ := Nat.mul_le_mul_left _ (le_trans (show _ ≤ z ^ 6 by monomial_bound hz) (by omega))
      _ = _ := (sq _).symm)
    (nonempty 4) (nonempty 5) (le_trans (by omega) ((forSeed 6 le_rfl).trans (columns 6)))
    (by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add]; exact pow (by omega))
  -- Its placement on the coordinates.
  obtain ⟨P, unused, splits⟩ := placement Y G _ _ _ _ _ _ wide.outside wide.disjoint forShort (wide.for_long_blocks large (B := N₁ ^ 2) hB) forSeed
  -- The array.
  have rare : (2 : ℝ) ^ #(G 0).set * (((N₁ ^ 2) ^ 3 : ℕ) * (1 / 2 ^ (8 * N₁))) ≤ 1 / 2 := by
    have := lose_factor (Z := 2 ^ #(G 0).set * (N₁ ^ 2) ^ 3) (x := #(G 0).set + N₁ * 6) (β := 1) (L := 8 * N₁)
      (by rw [pow_add, ← pow_mul, pow_mul 2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)) (by omega)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_two, mul_assoc, pow_one] at this
  obtain ⟨Ω, _, _, F, pseudorandom, always⟩ := M.exists_array P (splits _ _ entries) unused (wide.outside 0)
    (le_iSup (fun i => Thin (G i)) 0) entries (forErrors 0) rare
  refine ⟨Ω, ‹_›, ‹_›, F, pseudorandom.mono le_rfl ?_, fun ω => (always ω).mono le_rfl ?_⟩
  · have errors := lose_factor (x := 8 * z ^ 6 + z ^ g) (β := z ^ A + 1) (L := 2 ^ z ^ 4 + 1) le_rfl (by omega)
    have halves := lose_factor (Z := 2) (x := 1) (β := z ^ A) (L := z ^ A + 1) le_rfl (by omega)
    rw [Nat.cast_two, two_mul] at halves
    exact (add_le_add errors le_rfl).trans (halves.trans (Rounds.lv_eq _).ge)
  · have : ((N₁ ^ 2) ^ 3 * (N₁ ^ 2) ^ c₂ + 2) ^ c₁ ≤ z ^ g :=
      le_trans (Nat.pow_le_pow_left (by omega) _) ((forShort 1 le_rfl).trans (columns 1))
    omega

end NearLinearGoldreich
