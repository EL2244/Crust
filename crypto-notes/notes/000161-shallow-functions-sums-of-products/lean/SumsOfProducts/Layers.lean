import SumsOfProducts.Layers.AllLayers

/-!
# A short conversation for every layered function (Section 12)

This is the first half of the proof of Theorem 6.3. The scale `u` of the induction is taken to be a small enough power
of `K` that `K` players and `K ^ 2` messages are enough. The players end by announcing their shares of the output.
-/

noncomputable section

namespace SumsOfProducts

open Filter Set

/-- There are `K` players with small views who can determine any layered function with `K ^ 2` messages. -/
theorem exists_conversation (r A : ℕ) : ∃ e c : ℕ, 0 < e ∧ ∀ᶠ K : ℕ in atTop,
    ∀ (X : Type) [Fintype X], K ≤ Fintype.card X → Fintype.card X ≤ K ^ A →
      ∃ U : Fin K → View X, (∀ a, U a ∈ smallViews X e K) ∧
        ∀ (Y : Type) [Fintype Y] (f : BoolFun (X ⊕ Y)), Fintype.card Y ≤ K ^ A → IsLayered r (K ^ A) K f →
          ∃ 𝒦, Extends c K (K ^ 2) (range fun a => seen Y (U a)) ∅ (K ^ 2) 𝒦 ∧ f ∈ 𝒟 𝒦 := by
  -- The gates are numbered with `H` digits, and the fan-in grows by the factor `u ^ κ` over all the layers.
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * (A + 1) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (5 * H + 3) * r := ⟨_, rfl⟩
  obtain ⟨Λ, players⟩ := exists_players (ρ := κ + 1) κ.succ_pos H r le_rfl (b := 4) (by omega)
  obtain ⟨hi, players⟩ := players Λ
  obtain ⟨w, players, hw⟩ := (players.and (eventually_ge_atTop 2)).exists
  obtain ⟨c, players⟩ := players (8 * hi)
  refine ⟨8 * hi * (2 * (2 * (κ + 1))) + 1, c, by omega, ?_⟩
  filter_upwards [eventually_exists_root (κ := 2 * (κ + 1)) (by omega)
    (players.and ((eventually_ge_atTop (2 ^ (8 * hi))).and (eventually_ge_atTop (r * (2 * H + 1) + 2)))),
    eventually_gt_atTop (r + 2)]
  rintro K ⟨u, ⟨players, large, hu⟩, -, lower, upper⟩ hK X _ K_le le_pow
  have u_pos : 0 < u := by omega
  have K_pos : 0 < K := by omega
  have u_le : u ≤ K := (Nat.le_self_pow (by omega) u).trans lower
  have numbers : K ^ A * K ≤ u ^ ((κ + 1) * H) :=
    calc K ^ (A + 1) ≤ (u ^ (2 * (2 * (κ + 1)))) ^ (A + 1) := Nat.pow_le_pow_left upper _
      _ = u ^ ((κ + 1) * H) := by rw [← pow_mul, hH]; congr 1; ring
  obtain ⟨l, F, 𝒲, fits, speakers, run⟩ := players X (u_le.trans K_le)
  have words := fits.bounded.card_word.trans fits.short
  -- Everyone who speaks: the speakers of the layers, and the last players.
  have everyone : IsList K (smallViews X (8 * hi) u) (𝒲 ∪ range F.view) := by
    refine (speakers.union (.range words fun v => tensorViews_subset_smallViews (by positivity) (thin_of_le hw le_rfl)
      (Nat.mul_div_le l 4) fits.long fits.fewCharts large ⟨F, _, fits.bounded, v, rfl⟩)).mono ?_ le_rfl
    calc r * ((2 * H + 1) * u ^ (κ + 1)) + u ≤ u ^ (κ + 1) * u := by
          nlinarith [Nat.le_self_pow κ.add_one_ne_zero u]
      _ ≤ K := pow_le_of_pow_le (e := κ + 1 + 1) K_pos (by omega) lower
  have blind : (0 : View X) ∈ smallViews X (8 * hi * (2 * (2 * (κ + 1))) + 1) K := by
    rw [Submodule.zero_eq_bot]
    simp [mem_smallViews, finrank_bot]
  obtain ⟨U, small, listed⟩ :=
    (everyone.mono le_rfl ((smallViews_rescale upper).trans (smallViews_mono (Nat.le_succ _)))).exists_tuple blind
  refine ⟨U, small, fun Y _ f hY ⟨S, layers, output⟩ => ?_⟩
  have power_pos : 0 < K ^ A := by positivity
  obtain ⟨𝒦, talk, held⟩ := run Y (K ^ A) K S K_pos ((Nat.le_mul_of_pos_left K power_pos).trans numbers)
    (lt_of_lt_of_le (by rw [Fintype.card_sum]; nlinarith) numbers) layers
  obtain ⟨𝒦', reveal, revealed⟩ := reveal_shares fun _ : Unit => held output
  rw [← hκ] at talk reveal
  have fanIn : K * u ^ κ ≤ K ^ 2 := pow_two K ▸ Nat.mul_le_mul_left K (pow_le_of_pow_le K_pos (by omega) lower)
  have speaks {V} (h : V ∈ 𝒲 ∪ range F.view) : ∃ W ∈ range fun a => seen Y (U a), seen Y V ≤ W := by
    obtain ⟨a, rfl⟩ := listed h
    exact ⟨_, ⟨a, rfl⟩, le_rfl⟩
  refine ⟨𝒦', (((talk.mono le_rfl fanIn ?_ le_rfl).trans
    (reveal.mono le_rfl fanIn ?_ le_rfl)).mono_length ?_).mono_scale u_le, revealed ()⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact speaks (.inl hV)
  · rintro _ ⟨v, rfl⟩
    exact speaks (.inr ⟨v, rfl⟩)
  · have more : u ≤ K * u ^ κ * u ^ (κ + 1) :=
      (Nat.le_self_pow κ.succ_ne_zero u).trans (Nat.le_mul_of_pos_left _ (by positivity))
    calc K * u ^ κ * u ^ (κ + 1) + Fintype.card Unit * Fintype.card F.Word
        ≤ K * u ^ κ * u ^ (κ + 1) * 2 := by rw [Fintype.card_unit]; omega
      _ ≤ K * u ^ κ * u ^ (κ + 1) * u := Nat.mul_le_mul_left _ (by omega)
      _ = K * u ^ (2 * (κ + 1)) := by ring
      _ ≤ K ^ 2 := pow_two K ▸ Nat.mul_le_mul_left K lower

end SumsOfProducts
