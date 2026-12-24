import RandomWiring.Obstruction.Ready

/-!
# If the key is hard to recover, then not every fault can be noticed

Recovery procedures for both gadgets would give a fault attack on every good network, and a fault attack needs no fault.
But almost all networks are good, so one of them hides its key (Section 15.1). Where the paper calls a wiring weak, we
say that it has a fault attack.
-/

namespace RandomWiring
open Complexity Filter

variable {F : Type} [Words F] {a : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} {s ε : ℝ}

/-- **Lemma 15.2,** in the form in which it is used. If key recovery is hard with probability `ε`, and all but a
fraction `ε / 4` of the wirings are good, then some good wiring has no fault attack. -/
theorem exists_good_without_attack {h r Z₀ Z Z' : ℕ} {f : ℕ → State F a h → State F a h} {levels T : Finset ℕ}
    {fixed : RoundKeys F a h} {keys : Law (State F a h)} {Good : Wiring a h → Prop} (ε_pos : 0 < ε)
    (hard : ε ≤ ((unif (Wiring a h)).prod (randomOn T fixed)).pr fun (W, c) =>
      KeyRecoveryHard (Network.cipher ⟨S, M, W⟩ r f c) keys Z' (1 - ε))
    (most : ((unif (Wiring a h)).pr fun W => ¬Good W) ≤ ε / 4) (cipher : ∀ W, Network.Evaluable ⟨S, M, W⟩ r f Z₀)
    (random : levels ⊆ T) (Z₀_le : Z₀ ≤ Z) (Z_le : 11 * Z ^ 3 ≤ Z') :
    ∃ W, Good W ∧ IsEmpty (FaultAttack ⟨S, M, W⟩ r f levels Z (ε ^ 2 / 2)) := by
  by_contra! attacks
  have weak (W) (good : ¬¬Good W) : ((randomOn T fixed).pr fun c =>
      KeyRecoveryHard (Network.cipher ⟨S, M, W⟩ r f c) keys Z' (1 - ε)) ≤ ε / 2 := by
    obtain ⟨A⟩ := attacks W (not_not.1 good)
    refine le_trans (Law.pr_mono _ fun c hard B size => hard B (size.mono Z_le))
      ((A.rarely_hard (cipher W) Z₀_le random fixed keys ε_pos).trans_eq ?_)
    field_simp
  rw [Law.pr_prod] at hard
  have := hard.trans (Law.ex_le_add_pr _ (half_pos ε_pos).le (fun _ => Law.pr_le_one _ _) weak)
  linarith

variable (adm : Admissible S M) (s_pos : 0 < s) (s_lt : s < 1) (ε_pos : 0 < ε)
include adm s_pos ε_pos

/-- A large hard cipher has random constants near the five levels. However the gadgets are placed between these, some
good network resists all fault attacks with `a ^ x` bits of advice, for `x` up to about `s D`. -/
theorem exists_resistant_network (C₀ : ℕ) : ∃ C : ℕ, ∀ᶠ h in atTop, SomeCipherIsHard S M s ε C₀ h →
    ∃ (r : ℕ) (f : ℕ → State F a h → State F a h) (random : ℕ → Prop), r ≤ C₀ * Real.logb 2 (blockLength F a h) ∧
      (∀ x ∈ fiveLevels s (diffusion a h), ∃ ℓ, random ℓ ∧ |ℓ - x| ≤ √(diffusion a h)) ∧
      ∀ (P : Windows) (levels : Finset ℕ) (x : ℕ), P.Fit (diffusion a h) → (∀ ℓ ∈ levels, random ℓ) →
        P.ℓ₂ + P.H₂ ∈ levels → P.H₂ ≤ x → x + 2 ≤ s * diffusion a h →
        ∃ N : Network F a h, N.Ready r f (blockLength F a h ^ (C₀ + 5)) C P ∧
          IsEmpty (FaultAttack N r f levels (2 ^ a ^ x) (ε ^ 2 / 2)) := by
  obtain ⟨C, C_pos, most⟩ := most_networks_are_good adm
  refine ⟨C, ?_⟩
  filter_upwards [most (ε / 4) (by positivity), eventually_evaluable F adm.three_le C₀, eventually_gt_atTop 0,
    eventually_large_gadgets F adm.three_le (C₀ + 5)] with h most evaluable h_pos large
  rintro ⟨r, f, T, fixed, keys, rounds, first, schedule, five, hard⟩
  refine ⟨r, f, fun ℓ => ℓ ∈ T ∧ ℓ ≤ r, rounds, by simpa only [and_assoc] using five,
    fun P levels x fit random top le_x x_le => ?_⟩
  obtain ⟨large, size⟩ := large P fit
  have cipher (W) := evaluable ⟨S, M, W⟩ r f rounds first schedule
  obtain ⟨W, good, resists⟩ := exists_good_without_attack ε_pos hard (most P fit) cipher
    (fun ℓ mem => (random ℓ mem).1) (size.trans (Nat.pow_le_pow_right two_pos ((large.bound le_rfl).le le_x)))
    (attack_size_le adm.three_le h_pos s_pos.le x_le)
  exact ⟨⟨S, M, W⟩, ⟨adm, good, C_pos, cipher W, size, fit.ordered large.pos (random _ top).2, large⟩, resists⟩

include s_lt

/-- The procedures for the two gadgets do not both exist, whether the height `H` of the upper one is short or tall. -/
theorem not_both_gadgets (C₀ : ℕ) : ∃ C : ℕ, ∀ᶠ h in atTop, SomeCipherIsHard S M s ε C₀ h →
    ∀ H, H = diffusion a h ^ (2 / 3 : ℝ) ∨ H = s * diffusion a h / 1000 →
    ∀ e₁ e₂ : ℕ, 60 * C * e₁ ≤ s * diffusion a h → 2 * C * e₂ ≤ H →
    ∃ r H₂ : ℕ, r ≤ C₀ * Real.logb 2 (blockLength F a h) ∧ H₂ ≤ H ∧
      ¬(Notices F (ε ^ 2 / 4) (blockLength F a h) e₁ (cipherDepth F a r) (2 ^ a ^ (20 * H₂)) ∧
        Notices F (ε ^ 2 / 4) (blockLength F a h) e₂ (cipherDepth F a r) (3 * blockLength F a h ^ (C₀ + 5))) := by
  obtain ⟨C, resistant⟩ := exists_resistant_network adm s_pos ε_pos C₀
  refine ⟨C, ?_⟩
  filter_upwards [resistant,
    (tendsto_diffusion adm.three_le).eventually ((exists_windows s_pos s_lt).and (eventually_scales s_pos))]
    with h resistant ⟨windows, _, _, _⟩ hard H kind e₁ e₂ fits₁ fits₂
  obtain ⟨r, f, random, rounds, five, resistant⟩ := resistant hard
  obtain ⟨P, fit, J_eq, ends, ⟨_, _⟩, _, H₂_le⟩ := windows random five H kind
  -- The attack with two gadgets has `a ^ (24 H₁)` bits of advice, and `24 H₁` is about `s D / 2`.
  obtain ⟨N, ready, resists⟩ := resistant P P.ends (24 * P.H₁) fit ends (by simp [Windows.ends])
    (by have := fit.heights.1; omega) (by push_cast; linarith)
  refine ⟨r, P.H₂, rounds, H₂_le, fun ⟨lower, upper⟩ => not_nonempty_iff.2 resists ?_⟩
  rw [show ε ^ 2 / 2 = ε ^ 2 / 4 + ε ^ 2 / 4 by ring]
  exact ready.attack_of_two_gadgets J_eq (by positivity) lower upper (by linarith) (by linarith)

/-- If `s > 1/2`, then the procedure for the short upper gadget does not exist. -/
theorem not_upper_gadget (half_lt : 1 / 2 < s) (C₀ : ℕ) : ∃ C : ℕ, ∀ᶠ h in atTop, SomeCipherIsHard S M s ε C₀ h →
    ∀ e : ℕ, 2 * C * e ≤ diffusion a h ^ (2 / 3 : ℝ) →
    ∃ d, ¬Notices F (ε ^ 2 / 2) (blockLength F a h) e d (3 * blockLength F a h ^ (C₀ + 5)) := by
  obtain ⟨C, resistant⟩ := exists_resistant_network adm s_pos ε_pos C₀
  have room := eventually_mul_rpow_le 62 (sub_pos.2 half_lt) (p := 2 / 3) (q := 1) (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [resistant,
    (tendsto_diffusion adm.three_le).eventually ((exists_windows s_pos s_lt).and (room.and (eventually_scales s_pos)))]
    with h resistant ⟨windows, room, _, _, _⟩ hard e fits
  obtain ⟨r, f, random, -, five, resistant⟩ := resistant hard
  obtain ⟨P₀, fit₀, -, ends, -, le_H₂, H₂_le⟩ := windows random five _ (.inl rfl)
  obtain ⟨P, fit, same_ℓ, same_H, halfway, advice⟩ :=
    fit₀.exists_halfway (Nat.cast_pos.1 (by linarith : (0 : ℝ) < P₀.H₂))
  rw [← same_H] at le_H₂ H₂_le advice
  rw [Real.rpow_one] at room
  -- The attack with one gadget has `a ^ (J + 6 H₁)` bits of advice, and now `J + 6 H₁` is about `D / 2`.
  obtain ⟨N, ready, resists⟩ := resistant P {P.ℓ₂, P.ℓ₂ + P.H₂} (P.J + 6 * P.H₁) fit
    (fun ℓ mem => ends ℓ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rwa [same_ℓ, same_H] at mem))))
    (by simp) (by have := fit.heights.1; omega) (by linarith)
  exact ⟨cipherDepth F a r, fun upper => (ready.attack_of_one_gadget halfway upper (by linarith)).elim resists.false⟩

end RandomWiring
