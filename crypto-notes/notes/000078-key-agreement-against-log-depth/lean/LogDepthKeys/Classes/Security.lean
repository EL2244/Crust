import LogDepthKeys.Security.KeyAgreement
import LogDepthKeys.Classes.ParityPrograms

/-!
# Stronger eavesdroppers, and stronger assumptions (Section 5, Theorem 6.2)

The reduction only applies affine maps and takes one majority, so it works for any class that can do these two things.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

variable {c : ℝ} {ℓ : ℕ → ℕ} {μ : ∀ n, Law (Str (ℓ n) × F2)} {g : Family}

/-- All of `NC^(1+c)` reduces to an eavesdropper who succeeds at all large sizes. -/
theorem DisguisesAll.reducesTo (h : DisguisesAll c μ) (hc : 0 < c) (hg : g ∈ Family.NC (1 + c))
    {E : ∀ n, Str (ℓ n) → F2} {K : ℕ} (breaks : ∀ᶠ n : ℕ in atTop, 1 / n ^ K ≤ advantage (μ n) (E n)) :
    g.ReducesTo ⟨ℓ, E⟩ := by
  obtain ⟨C, circuit⟩ := hg
  have grows : Tendsto (fun n : ℕ => n ^ (24 * C + 1)) atTop atTop :=
    tendsto_atTop_mono (Nat.le_self_pow (by omega)) tendsto_id
  have exponent : 24 * C + 1 ≤ (24 * C + 1) * (2 * K + 4) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨(24 * C + 1) * (2 * K + 4), ?_⟩
  filter_upwards [circuit, grows.eventually breaks, grows.eventually (h.isMajorityOf K), eventually_ge_atTop 2]
    with n circuit breaks majority hn
  refine ⟨(Fintype.card_fin _).ge.trans (circuit.card_le.trans (Nat.pow_le_pow_right (by omega) (by omega))),
    _, Nat.pow_le_pow_right (by omega) exponent, _, (pow_mul ..).ge,
    majority _ breaks _ ?_ _ _ (circuit.rescale hn (by linarith) le_rfl)⟩
  exact le_trans (by linarith [Nat.zero_le (Nat.log 2 n)])
    (Nat.le_log_of_pow_le one_lt_two (two_pow_natLog_le_pow (by omega) (24 * C + 1)))

/-- **Theorem 6.2.** A closed class that contained a successful eavesdropper would contain `NC^(1+c)`. -/
theorem DisguisesAll.infinitelyOftenSecure {P : ℕ → Protocol} (h : DisguisesAll c fun n => (P n).session) (hc : 0 < c)
    {𝒞 : Set Family} (closed : ClosedUnderReductions 𝒞) (outside : ¬Family.NC (1 + c) ⊆ 𝒞) :
    InfinitelyOftenSecure P 𝒞 := fun _ hE _ breaks =>
  outside fun g hg => closed _ hE g (h.reducesTo hc hg (breaks.mono fun _ => not_lt.1))

/-- A function that is hard at all large sizes hides the key at all large sizes. -/
theorem DisguisesAll.hidden_everywhere (h : DisguisesAll c μ) (hc : 0 < c) (hg : g ∈ Family.NC (1 + c))
    (hard : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ¬HasCircuitOfDepth (g.fn n) (K * logb 2 n)) : HiddenFromNC1 μ Set.univ := by
  intro K
  obtain ⟨C, circuit⟩ := hg
  obtain ⟨K', flat⟩ := h.flattens K
  -- At the size `n` we disguise the member of the family with the index `2 ^ t`, a fixed root of `n`.
  have grows := (Nat.tendsto_div_const_atTop (n := 24 * C + 1) (by omega)).comp (Nat.tendsto_log_atTop one_lt_two)
  have members := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually
    (circuit.and (hard (K' * ((24 * C + 1) * 2))))
  filter_upwards [flat, grows.eventually (members.and (eventually_ge_atTop 1))] with n flat member _ E shallow
  have below := Nat.mul_div_le (Nat.log 2 n) (24 * C + 1)
  have above := Nat.lt_mul_div_succ (Nat.log 2 n) (b := 24 * C + 1) (by omega)
  rw [Function.comp_apply] at member
  generalize Nat.log 2 n / (24 * C + 1) = t at member below above
  obtain ⟨⟨circuit, hard⟩, ht⟩ := member
  refine not_le.1 fun breaks => hard (hasCircuitOfDepth_iff.2 ((flat E shallow breaks (C * (2 * t)) (by linarith) _ _
    (circuit.rescale (Nat.le_self_pow (by omega) 2) (by linarith) (by rw [Nat.log_pow one_lt_two]))).mono ?_))
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, ← Nat.cast_mul, Nat.floor_natCast, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left _ (above.le.trans (Nat.mul_le_mul_left _ (by omega)))

theorem Reduction.otherAssumptions (reduction : Reduction) : OtherAssumptions :=
  let ⟨c, hc, P, hP, disguises⟩ := reduction.exists_protocols
  ⟨c, hc, P, hP, {
    reduces _ _ breaks _ hg := disguises.reducesTo hc hg breaks
    other_classes _ := disguises.infinitelyOftenSecure hc
    all_sizes _ := disguises.hidden_everywhere hc }⟩

/-- `⊕L/poly` lies in `NC²`. -/
theorem weaker_assumption : WeakerAssumption := ⟨Family.parityL_subset_NC, fun outside =>
  (just_too_deep 2 one_lt_two).2 fun collapse => outside (Family.parityL_subset_NC.trans collapse)⟩

/-- The attack runs in `NC`. -/
theorem broken_by_collapse : BrokenByCollapse := by
  intro P hP equal
  obtain ⟨C, attack⟩ := hP.attack
  have collapse : Collapses 1.01 := not_not.1 (mt (separation_iff (by norm_num)).2 equal)
  refine (collapse.flatten (by norm_num) C).imp fun K flat => ?_
  filter_upwards [attack, flat] with n ⟨E, circuit, wins⟩ flat
  exact ⟨E, ⟨_, flat _ E circuit⟩, wins⟩

end LogDepthKeys
