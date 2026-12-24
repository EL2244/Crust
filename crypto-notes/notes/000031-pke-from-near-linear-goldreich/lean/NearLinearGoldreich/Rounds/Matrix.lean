import NearLinearGoldreich.Rounds.AllRounds
import NearLinearGoldreich.Shorten
import NearLinearGoldreich.Walk

/-! # A pseudorandom matrix with the hidden shape

We choose the numbers for the rounds at the scale z. The bias is 1/z, so that the grid has h = 32 q z² dimensions, and a pointer is
shorter than its part of the address by at most a fraction 1/(2z). A round saves a fraction 1/B² of the address, and B³ rounds
bring it down from N = z^g bits to the length at which the identity stops. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Rounds
open Filter Finset Pke Pke.WeakPrfs.Lin

theorem lv_eq (L : ℕ) : lv L = 1 / 2 ^ L := by rw [lv, Nat.cast_pow, Nat.cast_two]

/-- Losing a factor Z ≤ 2^x lowers the level by x. -/
theorem lose_factor {Z x β L : ℕ} (hZ : Z ≤ 2 ^ x) (le : x + β ≤ L) : (Z : ℝ) * (1 / 2 ^ L) ≤ 1 / 2 ^ β := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ hZ).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos le))

/-- (Parities), for all pointers of at most z^g bits at once. -/
theorem parities_at_scale {g : ℕ} (hg : 0 < g) (parities : Parities (2 * g)) (A : ℕ) : ∃ C, ∀ᶠ z : ℕ in atTop, ∀ v e L,
    0 < e → 2 * e * z ≤ v → v ≤ z ^ g → L ≤ z ^ A → ParitiesHard (v + e) v (z ^ C) (1 / z) (2 ^ L) (1 / 2 ^ L) := by
  obtain ⟨C, hard⟩ := parities A
  obtain ⟨v₀, hard⟩ := eventually_atTop.1 hard
  refine ⟨g * C, eventually_atTop.2 ⟨v₀ + 1, fun z hz v e L he long short hL Coin _ _ noise rate => ?_⟩⟩
  have zv : z ≤ v := (Nat.le_mul_of_pos_left _ (by omega)).trans long
  have pos : 0 < z := by omega
  have below {k : ℕ} (le : g ≤ k) : v ≤ z ^ k := short.trans (Nat.pow_le_pow_right pos le)
  have stretch : 2 * e ≤ surplus (2 * g) v := (le_surplus (by omega)).2 <| Nat.le_of_mul_le_mul_right
    (calc (2 * e) ^ (2 * g) * v ≤ (2 * e * z) ^ (2 * g) := mul_pow (2 * e) z _ ▸ Nat.mul_le_mul_left _ (below (by omega))
      _ ≤ v ^ (2 * g - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]; exact Nat.pow_le_pow_left long _) (pos.trans_le zv)
  have bias : (1 / z : ℝ) ^ (3 * (2 * g)) * v ≤ 1 := by
    rw [one_div_pow, mul_comm, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast below (by omega)
  replace hL := hL.trans (Nat.pow_le_pow_left zv A)
  refine (hard v (by omega) _ _ _ (by omega) (pow_mul z g C ▸ Nat.pow_le_pow_left short C) (by positivity) bias Coin noise rate).mono
    (Nat.pow_le_pow_right two_pos hL) ?_
  simpa only [lv_eq, Nat.cast_one, one_mul] using lose_factor (Z := 1) (x := 0) le_rfl ((Nat.zero_add L).trans_le hL)

/-- An address of d bits is cut into h parts of v + e bits, where e is about d/B. -/
theorem exists_parts {h z B d : ℕ} (hh : 0 < h) (hz : 0 < z) (hB : 6 * z * h ≤ B) (hd : B ≤ d) :
    ∃ v e, 0 < e ∧ 2 * e * z ≤ v ∧ v ≤ d ∧ d ≤ h * (v + e) ∧ h * (v + 1 + e) ≤ d + B ∧ d ≤ B * e := by
  have six : 6 * h ≤ B := le_trans (Nat.mul_le_mul_right _ (by omega)) hB
  have one : 0 < d / B := Nat.div_pos hd (by omega)
  have room : 6 * (d / B * z) ≤ d / h := (Nat.le_div_iff_mul_le hh).2 <|
    le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (d / B) hB).trans (Nat.mul_div_le d B))
  have e₁ := Nat.le_mul_of_pos_left z one
  have e₂ := Nat.le_mul_of_pos_right (d / B) hz
  have low := Nat.mul_div_le d h
  refine ⟨d / h - d / B, d / B + 1, Nat.succ_pos _, by rw [mul_assoc, add_one_mul]; omega, (Nat.sub_le ..).trans (Nat.div_le_self ..), ?_, ?_,
    (Nat.lt_mul_div_succ d (by omega)).le⟩
  · rw [show d / h - d / B + (d / B + 1) = d / h + 1 by omega]
    exact (Nat.lt_mul_div_succ d hh).le
  · rw [show d / h - d / B + 1 + (d / B + 1) = d / h + 2 by omega, mul_add]
    omega

/-- Saving a fraction 1/n, n k times, leaves at most n + 1 of 2^k bits. -/
theorem enough_rounds {n k d : ℕ} (hn : 0 < n) (hd : d ≤ 2 ^ k) : (fun d => d - d / n)^[n * k] d ≤ n + 1 := by
  have inv : 1 / (n : ℝ) * n = 1 := one_div_mul_cancel (by positivity)
  have pos : (0 : ℝ) < 1 / n := by positivity
  have shrink : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast hn))
  have decay := mul_le_mul_of_nonneg_left (one_sub_inv_pow_le hn k) (Nat.cast_nonneg d)
  generalize 1 / (n : ℝ) = κ at *
  have step (d : ℕ) : ((d - d / n : ℕ) : ℝ) - n ≤ (1 - κ) * (d - n) := by
    have : (d : ℝ) ≤ n * ((d / n : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ d hn).le
    have := mul_le_mul_of_nonneg_left this pos.le
    rw [← mul_assoc, inv] at this
    rw [Nat.cast_sub (Nat.div_le_self ..)]
    linarith
  have steps (j : ℕ) : (((fun d => d - d / n)^[j] d : ℕ) : ℝ) - n ≤ d * (1 - κ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step _).trans ((mul_le_mul_of_nonneg_left ih shrink).trans_eq (by ring))
  have := (steps (n * k)).trans (decay.trans (lose_factor (β := 0) hd le_rfl))
  rw [pow_zero, div_one, sub_le_iff_le_add'] at this
  exact_mod_cast this

theorem card_fullRow (L : Layout) (J : ℕ) (Rest : Type) [Fintype Rest] :
    Fintype.card (FullRow L (Fin J) Rest) = 2 ^ ((L.f * L.T + L.f' * L.T') * J) * Fintype.card Rest := by
  simp [pow_add, pow_mul]

/-- **Noisy parities give a pseudorandom matrix with the hidden shape.** It has addresses of z^g bits and comes from B³ rounds. -/
theorem exists_shapedMatrix : ∃ c, ∀ g, 0 < g → Parities (2 * g) → ∀ A, ∀ᶠ z : ℕ in atTop, ∀ (B q f f' : ℕ) (Rest : Type) [Fintype Rest],
    0 < q → 192 * q * z ^ 3 ≤ B → 0 < f → 0 < f' → B ^ 3 * (B ^ c * f * f') ≤ z ^ g → Fintype.card Rest ≤ 2 ^ (10 * z ^ g) →
    Nonempty (ShapedMatrix ⟨B ^ c, f, B ^ c * f, f'⟩ Rest (univ : Finset (Fin (B ^ 3))) (B ^ c + B ^ 3) (B ^ 3 * (B ^ c * f * f')) (z ^ g)
      (2 ^ z ^ A) (1 / 2 ^ (z ^ A + 1)) ((B ^ 3 : ℕ) * (1 / 2 ^ q))) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c, identity⟩ := shorten
  refine ⟨c, fun g hg parities A => ?_⟩
  obtain ⟨B₀, identity⟩ := eventually_atTop.1 (identity g)
  obtain ⟨C, hard⟩ := parities_at_scale hg parities (A + g + 1)
  have pointers : ∀ᶠ z : ℕ in atTop, 2 * z ^ C ≤ 2 ^ z := by growth
  have addresses : ∀ᶠ z : ℕ in atTop, z ^ g ≤ 2 ^ z := by growth
  filter_upwards [hard, pointers, addresses, eventually_ge_atTop (B₀ + 373)] with z hard pointers addresses large B q f f' Rest _ hq hB hf hf' fits rest
  have zpos : 0 < z := by omega
  have : NeZero (z ^ C) := ⟨by positivity⟩
  have level : 372 * z ^ g + z ^ A ≤ z ^ (A + g + 1) := by
    have := Nat.pow_le_pow_right zpos (Nat.le_add_right A g)
    have := Nat.pow_le_pow_right zpos (Nat.le_add_left g A)
    exact le_trans (by omega) (Nat.mul_le_mul_left (z ^ (A + g)) (show 373 ≤ z by omega))
  -- The walk.
  obtain ⟨W⟩ := exists_walk zpos hq
  replace hB : 6 * z * (32 * q * z ^ 2) ≤ B := le_trans (le_of_eq (by ring)) hB
  have hpos : 0 < 32 * q * z ^ 2 := by positivity
  generalize 32 * q * z ^ 2 = h at *
  have zh : z * h ≤ B := le_trans (Nat.mul_le_mul_right _ (by omega)) hB
  have zB : z ≤ B := (Nat.le_mul_of_pos_right _ hpos).trans zh
  have Bpos : 0 < B := by omega
  have zN : z ≤ z ^ g := Nat.le_self_pow hg.ne' z
  have cube : B ^ 3 ≤ B ^ 3 * (B ^ c * f * f') := Nat.le_mul_of_pos_right _ (by positivity)
  -- One number Z bounds all the sizes.
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (12 * z ^ g) := ⟨_, rfl⟩
  have below {n : ℕ} (le : n ≤ 12 * z ^ g) : 2 ^ n ≤ Z := hZ ▸ pow le
  have big : 64 ≤ Z := below (n := 6) (by omega)
  have columns : 2 ^ z ^ g ≤ Z := below (by omega)
  have rows : Fintype.card (FullRow ⟨B ^ c, f, B ^ c * f, f'⟩ (Fin (B ^ 3)) Rest) ≤ Z := by
    have : (f * B ^ c + f' * (B ^ c * f)) * B ^ 3 ≤ 2 * (B ^ 3 * (B ^ c * f * f')) :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hf') _)).trans_eq (by ring)
    rw [card_fullRow]
    exact (Nat.mul_le_mul (pow this) rest).trans ((pow_add ..).ge.trans (below (by omega)))
  -- One round for every address that is longer than the seed's.
  have round (d : ℕ) (long : B ^ 3 * (B ^ c * f * f') ≤ d) (short : d ≤ z ^ g) : Nonempty (Round ⟨B ^ c, f, B ^ c * f, f'⟩
      (FullRow ⟨B ^ c, f, B ^ c * f, f'⟩ (Fin (B ^ 3)) Rest) (B ^ c) d (d - d / B ^ 2) q (2 ^ z ^ A + Z ^ 15) (Z ^ 12)
      ((Z ^ 3 : ℕ) * (1 / 2 ^ (372 * z ^ g + z ^ A)))) := by
    have Bd : B ≤ d := (Nat.le_self_pow (by decide) B).trans (cube.trans long)
    obtain ⟨v, e, he, stretch, hv, covers, length, saves⟩ := exists_parts hpos zpos hB Bd
    refine exists_round W (hard v e _ he stretch (hv.trans short) level)
      (fun I K T _ _ _ E => identity B (by omega) _ d I K T E rfl rfl hf hf' ((Nat.le_mul_of_pos_left _ (by positivity)).trans long)
        (short.trans (Nat.pow_le_pow_left zB g)))
      (by positivity) hpos (Nat.sub_le ..) covers length ((Nat.le_mul_of_pos_left _ zpos).trans zh)
      ((Nat.pow_le_pow_left pointers h).trans ((pow_mul ..).ge.trans (pow zh))) saves big (below (by omega)) rows
      (le_trans (by omega) (below (n := z) (by omega))) ?_
    rw [pow_add, show 2 ^ (372 * z ^ g) = Z ^ 31 by rw [hZ, ← pow_mul]; congr 1; omega]
    monomial_bound big
  -- All of them.
  obtain ⟨M⟩ := all_rounds (S' := 2 ^ z ^ A) (L := ⟨B ^ c, f, B ^ c * f, f'⟩) (Nat.pow_pos Bpos) (fun d => Nat.sub_le d (d / B ^ 2)) (by positivity) round
    (Nat.add_le_add_left (by monomial_bound big) _) univ (z ^ g) le_rfl (by
      rw [card_univ, Fintype.card_fin]
      refine (enough_rounds (n := B ^ 2) (k := B) (by positivity) ?_).trans (le_trans (Nat.pow_lt_pow_right (by omega) (by decide)) cube)
      exact addresses.trans (pow zB))
  rw [card_univ, Fintype.card_fin] at M
  refine ⟨{ M with pseudorandom := M.pseudorandom.mono le_rfl ?_ }⟩
  rw [← mul_assoc, ← Nat.cast_mul]
  refine lose_factor (x := z ^ g + 12 * z ^ g * 3) ?_ (by omega)
  rw [pow_add, pow_mul 2 _ 3, ← hZ]
  exact Nat.mul_le_mul_right _ ((cube.trans fits).trans Nat.lt_two_pow_self.le)

end NearLinearGoldreich.Rounds
