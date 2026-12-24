import ThreeXors.GeneralTheorem.ExplicitTree.ConstructionAtOneScale

/-! # LPN at an inverse-polynomial noise rate

Hardness of LPN with dimension 2^(q z) and noise rate at most 2^-z gives pads, a weak pseudorandom function and a hard
hint problem (`low_hyp`). The general theorem then yields `StandardLpn.LowRate`, in both the polynomial and the
subexponential case (`low_rate_of_steps`). Both results take their steps as hypotheses, and `StandardLpn.lean` supplies
them.

The main theorem does not need this file. -/

open scoped Classical

noncomputable section
namespace Pke.GeneralProof
open Filter Pke.WeakPrfs.Lin

/-- For each q there is one setting (W, j) in which LPN gives the hypothesis of the general theorem at every large scale
z. LPN has to be hard for all ζ ≥ z, in dimension 2^(q ζ) with 2^(C ζ) samples and rate at most 2^-ζ, because pads need
a lower rate for larger subcubes. Security loses a factor 2^(M z). -/
theorem low_hyp (In : LpnTranslatesAndWeakens) (Li : LowRankPlusSparseGivesPads) (Lo : LowRateGivesLowRankPlusSparse)
    (Vo : MajorityErrorBounds) (Pa : LpnGivesShallowWeakPrf) (Hi : LpnGivesHardHint) {κ c₀ q : ℕ}
    (large : Generic.Large κ c₀) (hq : 0 < q) :
    ∃ W j C M z₀, Generic.Setting c₀ W j ∧ ∀ (a b : ℕ → ℕ), ∀ z ≥ z₀, ∀ L ≤ 2 ^ z,
      (∀ ζ ≥ z, a ζ * 2 ^ ζ ≤ b ζ + 1 ∧ LpnHardAt (2 ^ (q * ζ)) (2 ^ (C * ζ)) (a ζ) (b ζ) (L + M * z)) →
      HypI κ W j z L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨v, Vo⟩ := Vo
  obtain ⟨c, Pa⟩ := Pa
  obtain ⟨h, Hi⟩ := Hi
  -- The weak pseudorandom function takes about 2^ρ votes, with ρ = O(j). So its depth W is O(j), and every large j
  -- gives a setting.
  obtain ⟨t, ht⟩ : ∃ t, t = 256 * ((2 : ℕ).log2 + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Generic.E κ := ⟨_, rfl⟩
  have e₁ : ∀ᶠ j : ℕ in atTop, c₀ ^ 2 * (j + 2) ≤ 2 ^ j := by growth
  have e₂ : ∀ᶠ j : ℕ in atTop, 4 * c₀ ^ 2 * (c * (j * E + v + 4 + 1) * (q + 1) + h * (q + 2) + 1 + 12) ^ 2 ≤ 2 ^ j := by
    growth
  obtain ⟨j, e₁, e₂, hj⟩ := (e₁.and (e₂.and (eventually_ge_atTop (t + (q + 2))))).exists
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = j * E + v + 4 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = c * (ρ + 1) * (q + 1) + h * (q + 2) + 1 := ⟨_, rfl⟩
  rw [← hρ, ← hW] at e₂
  have set : Generic.Setting c₀ W j := ⟨by omega, by omega, e₁, e₂⟩
  -- This number of votes, a constant multiple of U, is enough at rate 2^-z.
  obtain ⟨U, hU⟩ : ∃ U, U = Generic.U κ j := ⟨_, rfl⟩
  have Up : 0 < U := hU ▸ Nat.pow_pos (Nat.two_pow_pos j)
  obtain ⟨J, hJ⟩ : ∃ J, J + 1 = 2 ^ ρ := ⟨2 ^ ρ - 1, Nat.sub_add_cancel (Nat.two_pow_pos _)⟩
  have vJ : 9 * (U * v) ≤ J := by
    have e : 2 ^ ρ = U * 2 ^ v * 16 := by rw [hρ, pow_add, pow_add, pow_mul, hU, hE]; rfl
    have := Nat.mul_le_mul_left U (show v + 1 ≤ 2 ^ v from Nat.lt_two_pow_self)
    rw [mul_add] at this
    omega
  -- Choose C and M, and let z be large.
  have e₃ : ∀ᶠ z : ℕ in atTop, 5 * (U * z) + 2 * ((W + 1) * z) + 2 ≤ 2 ^ z := by growth
  obtain ⟨z₁, e₃⟩ := eventually_atTop.1 e₃
  refine ⟨W, j, 7 * U + 2 * (W + 1), 2 * 2 ^ j + 2 * (q * U) + 2 * U + 1, z₁ + 7000 + ρ + q + v + c + h, set,
    fun a b z hz L hL H => ?_⟩
  replace e₃ := e₃ z (by omega)
  have eM : (2 * 2 ^ j + 2 * (q * U) + 2 * U + 1) * z = 2 * (2 ^ j * z) + q * (2 * (U * z)) + 2 * (U * z) + z := by ring
  have eC : (7 * U + 2 * (W + 1)) * z = 7 * (U * z) + 2 * ((W + 1) * z) := by ring
  rw [eM] at H
  have zn : z ≤ U * z := Nat.le_mul_of_pos_left _ Up
  have zu : 2 ^ 1 * z ≤ 2 ^ j * z := Nat.mul_le_mul_right _ (pow (by omega))
  have qz : z ≤ q * z := Nat.le_mul_of_pos_left _ hq
  obtain ⟨rate, hard⟩ := H z le_rfl
  rw [eC] at hard
  unfold HypI
  rw [← hU]
  refine ⟨Li κ j z _ q (z + 1) z L
    ⟨large.1, setting_fits_tree large set, by omega, hU ▸ le_rfl, two_pos, ?_, by omega⟩
    (by omega) (by rw [pow_succ]; omega) fun f lo hi => ?_, ?_, ?_⟩
  -- Pads. The exponent q of the rank is small compared with ω.
  · rw [← ht]
    exact (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans ((pow_add ..).ge.trans (pow hj))
  -- For subcubes of dimension f, use LPN at rate 2^-(f + 1).
  · obtain ⟨rate, hard⟩ := H (f + 1) (by omega)
    have := Nat.mul_le_mul_left q hi
    have := Nat.mul_le_mul_left (7 * U + 2 * (W + 1)) (show z ≤ f + 1 by omega)
    exact Lo _ _ _ _ _ _ _ _ (pow (by rw [mul_add]; omega)) rate (by omega)
      (In.2 _ _ _ _ _ _ _ (pow (by omega)) le_rfl hard)
  -- The weak pseudorandom function.
  · have e : (q + 1) * z = q * z + z := by ring
    have p := pow (show z + 1 ≤ (q + 1) * z by omega)
    have p' := Nat.two_pow_pos z
    rw [pow_succ] at p
    have vote := (Vo (a z) (b z) J (4 * (U * z) + 5)).2 z rate (by omega) (le_trans ((Nat.mul_le_mul_left v
      (show _ ≤ 9 * (U * z) by omega)).trans_eq (by ring)) (Nat.mul_le_mul_right z vJ))
    have dec := Pa (U * z) _ _ _ J ρ ((q + 1) * z) L hJ vote (pow (by omega)) (by omega) (by omega)
      (In.2 _ _ _ _ _ _ _ (pow (by omega)) (by omega) hard)
    have d : c * (ρ + 1) ≤ c * (ρ + 1) * (q + 1) := Nat.le_mul_of_pos_right _ q.succ_pos
    exact (dec.deep (by omega)).wide ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  -- The hint problem, with about 2^(z + 3) votes.
  · obtain ⟨J', hJ'⟩ : ∃ J', J' + 1 = 2 ^ (z + 2) := ⟨2 ^ (z + 2) - 1, Nat.sub_add_cancel (Nat.two_pow_pos _)⟩
    have vote := (Vo (a z) (b z) J' (L + 2 * ((W + 1) * z) + 2)).2 z rate (by omega) ((mul_comm ..).trans_le
      (Nat.mul_le_mul (by rw [pow_add] at hJ'; omega) (by omega)))
    refine Hi _ (q * z) _ _ _ J' (z + 2) L hJ' vote le_rfl ?_ (In.2 _ _ _ _ _ _ _ (pow (by omega)) (by omega) hard)
    refine le_trans ?_ (Nat.mul_le_mul_right z (show h * (q + 2) ≤ W + 1 by omega))
    rw [mul_assoc, add_mul]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Apply the general theorem in the setting of `low_hyp`. Both the polynomial and the subexponential case absorb the
loss of 2^(M z). -/
theorem low_rate_of_steps (En : GeneralSchemesExist) (Le : FixedSettingGivesConclusions) (In : LpnTranslatesAndWeakens)
    (Li : LowRankPlusSparseGivesPads) (Lo : LowRateGivesLowRankPlusSparse) (Vo : MajorityErrorBounds)
    (Pa : LpnGivesShallowWeakPrf) (Hi : LpnGivesHardHint) : StandardLpn.LowRate := fun q hq => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c₀, a₁, En⟩ := En
  obtain ⟨W, j, C, M, z₀, set, main⟩ := low_hyp In Li Lo Vo Pa Hi En.1 hq
  refine ⟨C, fun a b rate => ?_⟩
  -- The assumption on LPN gives the hypothesis of the general theorem at each large scale.
  have step {z L : ℕ} (hz : z₀ + 2 ≤ z) (hL : L ≤ 2 ^ z)
      (H : ∀ ζ ≥ z, ∃ L', L + M * z ≤ L' ∧ StandardLpn.Hard (2 ^ (q * ζ)) (2 ^ (C * ζ)) (a ζ) (b ζ) L') :=
    main a (fun ζ => b ζ - 1) z (by omega) L hL fun ζ hζ => by
      obtain ⟨pos, le⟩ := rate ζ (by omega)
      obtain ⟨L', hL', hard⟩ := H ζ hζ
      rw [← Nat.sub_add_cancel pos] at hard le
      exact ⟨le, In.2 _ _ _ _ _ _ _ le_rfl hL' (In.1 _ _ _ _ _ hard)⟩
  obtain ⟨pol, sub⟩ := Le c₀ a₁ En W j set
  refine ⟨fun H => pol fun i => ?_, fun r hr ⟨N, H⟩ => sub (2 * r) (by omega) ?_⟩
  -- The polynomial case.
  · obtain ⟨N, H⟩ := H (i + M)
    have ev : ∀ᶠ z : ℕ in atTop, i * z ≤ 2 ^ z := by growth
    obtain ⟨z₁, ev⟩ := eventually_atTop.1 ev
    exact ⟨N + z₁ + z₀ + 2, fun z hz => step (by omega) (ev z (by omega)) fun ζ hζ =>
      ⟨_, (add_mul ..).ge.trans (Nat.mul_le_mul_left _ hζ), H ζ (by omega)⟩⟩
  -- The subexponential case, with 2r in place of r.
  · have ev : ∀ᶠ z : ℕ in atTop, M * z ≤ 2 ^ (z / (2 * r)) :=
      UpExp.eventually_le_two_pow (α := 1) (by growth) (LowExp.id.div_const one_pos (by omega)) one_pos
    obtain ⟨z₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨N + z₁ + z₀ + 2 + 2 * r,
      fun z hz => step (by omega) (pow (Nat.div_le_self ..)) fun ζ hζ => ⟨_, ?_, H ζ (by omega)⟩⟩
    have a₁ := ev z (by omega)
    have a₂ : 1 ≤ z / (2 * r) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have a₃ : 2 * (z / (2 * r)) ≤ ζ / r :=
      (Nat.le_div_iff_mul_le hr).2 (le_of_eq_of_le (by ring) ((Nat.div_mul_le_self z (2 * r)).trans hζ))
    have a₄ := pow (show z / (2 * r) + 1 ≤ ζ / r by omega)
    rw [pow_succ] at a₄
    omega

end Pke.GeneralProof
