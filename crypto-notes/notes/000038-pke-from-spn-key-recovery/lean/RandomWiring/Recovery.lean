import RandomWiring.Recovery.Circuits

/-!
# Finding the key with a fault

Section 14.2. In a good wiring, one recovery procedure for each gadget gives a fault attack. With more advice, a
procedure for the upper gadget alone does. These attacks really tamper with the constants; `FaultAttack.rarely_hard`
then makes the fault imaginary.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 4096

noncomputable section
namespace RandomWiring
open Complexity Cryptography

variable {F : Type} [Words F] {a h r μ₁ e₁ μ₂ e₂ Z₀ : ℕ} {δ : ℝ} {N : Network F a h} {P : Windows} {U₁ U₂ : Bottom a h}
  {f : ℕ → State F a h → State F a h}

/-- The fault of a gadget changes its two end levels, and depends only on the levels between them. -/
theorem Faults.rereadable {ℓ H μ e : ℕ} {U : Bottom a h} (faults : Faults N r ℓ H μ e U) {levels : Finset ℕ}
    (start : ℓ ∈ levels) (stop : ℓ + H ∈ levels) (outside : ∀ i ∈ levels, i ≤ ℓ ∨ ℓ + H ≤ i) (ψ : Str μ → F2) :
    Rereadable levels fun κ => (faults.fault κ).Δ ψ where
  eq_zero κ i free := faults.Δ_eq_zero κ ψ i (fun same => free (same ▸ start)) fun same => free (same ▸ stop)
  blind κ κ' same := by
    refine congrArg (·.Δ ψ) (faults.fault_congr κ κ' fun w mem => congrFun (same w.1 fun level => ?_) w.2)
    have := faults.inner_level w mem
    have := outside _ level
    omega

/-- **Proposition 15.5, Step 2,** with a real fault. A recovery procedure for the upper gadget gives a fault attack with
about `a ^ J` bits of advice. -/
theorem faultAttack_of_one_gadget (adm : Admissible N.S N.M) (cipher : N.Evaluable r f Z₀) (Z₀_le : Z₀ ≤ 2 ^ a ^ P.H₂)
    (good : N.W.HasControls P U₁ U₂) (ordered : P.Ordered r) (large : P.Large F a h) (halfway : P.ℓ₂ ≤ 2 * P.J + P.H₁)
    (faults : Faults N r P.ℓ₂ P.H₂ μ₂ e₂ U₂) (μ_le : μ₂ ≤ a ^ P.H₂)
    (upper : HasRecoveryProcedure F (blockLength F a h) μ₂ e₂ (cipherDepth F a r) (3 * Z₀) δ) :
    Nonempty (FaultAttack N r f {P.ℓ₂, P.ℓ₂ + P.H₂} (2 ^ a ^ (P.J + 6 * P.H₁)) δ) := by
  obtain ⟨plan, guessable, works⟩ := exists_upperPlan adm good ordered large halfway faults
  choose Δ_eq size V key tests using works
  obtain ⟨R⟩ :=
    upper (State F a h) (Fin h × Query F a) Unit len_state (large.card_le_sq large.query (by omega)) (by simp)
  have := large.twenty_le
  have := large.heights
  let fault (plan : UpperPlan F a h μ₂) (ω) := plan.Δ (R.switch ω)
  let circuit (plan : UpperPlan F a h μ₂) (ω c) (codebook : State F a h → State F a h) :=
    upperAttack r N f R plan.firstKey ω c (plan.plaintexts, fun q b p => codebook (plan.plaintexts q b p))
  refine ⟨{
    Coins := R.Coins
    coins := R.coins
    fault := fun κ => fault (plan κ)
    circuit := fun κ => circuit (plan κ)
    guessable := guessable.comp fun plan => (fault plan, circuit plan)
    rereadable := fun ω => ?_
    size := fun κ ω c => ((hasCirc_upperAttack R cipher (size κ) le_rfl ω c).comp_proj
      ((IsProj.const _).prodMk (isProj_ciphertexts _))).mono ?_
    succeeds := fun c k => upperAttack_succeeds R cipher (size _) le_rfl (tests (roundKeys f c k)) (key _) }⟩
  · simpa only [fault, Δ_eq] using
      faults.rereadable (levels := {P.ℓ₂, P.ℓ₂ + P.H₂}) (by simp) (by simp) (by simp) (R.switch ω)
  · have cipher := large.tower (j := 2 * P.H₂) Z₀_le (by omega)
    exact large.tower_le (((AtMostPow.of_le_base cipher.1 cipher.1).mul cipher).add (large.procedure μ_le le_rfl))
      (by omega) (by omega)

/-- The sizes of the parts of the lower decoder are at most exponential in `a ^ O(H₂)`. -/
theorem Windows.Large.decoderBound (large : P.Large F a h) (cipher : N.Evaluable r f Z₀) (Z₀_le : Z₀ ≤ 2 ^ a ^ P.H₂)
    (μ_le : μ₂ ≤ a ^ P.H₂) : DecoderBound F a h P.L μ₂ Z₀ (2 ^ a ^ (19 * P.H₂)) := by
  have size := large.tower (j := 19 * P.H₂) Z₀_le (by omega)
  have procedure := large.procedure (j := 19 * P.H₂) μ_le (by omega)
  have values : len (Probe F a P.L → F) ≤ a ^ (19 * P.H₂) := by
    rw [len_fun, len_word]
    exact (large.probe.mul large.width).le (by omega)
  refine ⟨size, procedure, large.tower (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos values)) le_rfl,
    large.tower (values.trans Nat.lt_two_pow_self.le) le_rfl, ?_⟩
  rw [len_fun, len_fun, len_fun, len_state]
  exact (size.of_le ((large.card_le_sq large.query (by omega)).trans cipher.n_le)).mul <|
    (large.tower (j := 19 * P.H₂) (large.word.2.trans Nat.lt_two_pow_self.le) (by omega)).mul <|
    (procedure.of_le (by simpa using Nat.pow_le_pow_right two_pos (Nat.le_self_pow two_ne_zero μ₂))).mul <|
    size.of_le ((Nat.le_self_pow two_ne_zero _).trans cipher.n_le)

/-- **Proposition 14.4,** with a real fault. Recovery procedures for both gadgets give a fault attack with `a ^ (24 H₁)`
bits of advice. The lower procedure has to cope with circuits that contain the upper one. -/
theorem faultAttack_of_two_gadgets (adm : Admissible N.S N.M) (cipher : N.Evaluable r f Z₀) (Z₀_le : Z₀ ≤ 2 ^ a ^ P.H₂)
    (good : N.W.HasControls P U₁ U₂) (ordered : P.Ordered r) (large : P.Large F a h) (J_eq : P.J = 10 * P.H₁)
    (faults₁ : Faults N r P.ℓ₁ P.H₁ μ₁ e₁ U₁) (μ₁_le : μ₁ ≤ a ^ P.H₁)
    (faults₂ : Faults N r P.ℓ₂ P.H₂ μ₂ e₂ U₂) (μ₂_le : μ₂ ≤ a ^ P.H₂) (δ_nonneg : 0 ≤ δ)
    (lower : HasRecoveryProcedure F (blockLength F a h) μ₁ e₁ (cipherDepth F a r) (2 ^ a ^ (20 * P.H₂)) δ)
    (upper : HasRecoveryProcedure F (blockLength F a h) μ₂ e₂ (cipherDepth F a r) (3 * Z₀) δ) :
    Nonempty (FaultAttack N r f {P.ℓ₁, P.ℓ₁ + P.H₁, P.ℓ₂, P.ℓ₂ + P.H₂} (2 ^ a ^ (24 * P.H₁)) (δ + δ)) := by
  obtain ⟨plan, guessable, works⟩ := exists_plan adm good ordered large J_eq faults₁ faults₂
  choose Δ₁_eq Δ₂_eq size V₁ V₂ works using works
  have := large.twenty_le
  have := large.heights
  have := ordered.lower_lt
  have bound := large.decoderBound cipher Z₀_le μ₂_le
  have queries := large.card_le_sq large.query (by omega)
  obtain ⟨R₂⟩ := upper (State F a h) (Fin h × Query F a) Unit len_state queries (by simp)
  obtain ⟨R₁⟩ := lower (State F a h) (Fin h × Probe F a P.L) ((Probe F a P.L → F) → Family F a h (Query F a) μ₂)
    len_state (large.card_le_sq large.probe (by omega))
    (by rw [len_fun]; exact large.tower_le (bound.cases.mul bound.family) (by omega) (by omega))
  have decoder (κ) := hasCirc_lowerDecoder R₂ cipher (size κ) le_rfl bound (queries.trans cipher.n_le)
  have enough : Z₀ + (2 ^ a ^ (19 * P.H₂)) ^ 10 ≤ 2 ^ a ^ (20 * P.H₂) :=
    large.tower_le (bound.cipher.add ⟨bound.cipher.1, le_rfl⟩) (by omega) (by omega)
  let fault (plan : Plan F a h P.L μ₁ μ₂) (ω : R₂.Coins × R₁.Coins) := plan.Δ₂ (R₂.switch ω.1) + plan.Δ₁ (R₁.switch ω.2)
  let circuit (plan : Plan F a h P.L μ₁ μ₂) (ω : R₂.Coins × R₁.Coins) := twoGadgetAttack r N f R₁ R₂ plan ω.1 ω.2
  refine ⟨{
    Coins := R₂.Coins × R₁.Coins
    coins := R₂.coins.prod R₁.coins
    fault := fun κ => fault (plan κ)
    circuit := fun κ => circuit (plan κ)
    guessable := guessable.comp fun plan => (fault plan, circuit plan)
    rereadable := fun ω => ?_
    size := fun κ ω c => (hasCirc_twoGadgetAttack R₁ cipher (decoder κ ω.1 c) enough ω.2).mono ?_
    succeeds := fun c k => ?_ }⟩
  · simp only [fault, Δ₁_eq, Δ₂_eq]
    exact (faults₂.rereadable (by simp) (by simp) (by simp; omega) _).add
      (faults₁.rereadable (by simp) (by simp) (by simp; omega) _)
  · exact large.tower_le ((large.tower (j := 2 * P.H₁) (le_of_add_le_right enough) (by omega)).add
      (large.procedure μ₁_le le_rfl)) (by omega) (by omega)
  · intro κ
    -- Except with probability `δ`, the coins of the upper procedure make the decoder work. Fix such coins.
    have decodes := upperAttack_succeeds R₂ cipher (size κ) le_rfl (c := c) (k := k) (works κ).upper (works κ).key
    rw [Law.pr_prod]
    refine (Law.ex_le_add_pr _ δ_nonneg (fun _ => Law.pr_le_one _ _) fun ω₂ decodes => ?_).trans
      (add_le_add le_rfl decodes)
    let σ := fun values q b p => N.encrypt (κ + (plan κ).Δ₂ (R₂.switch ω₂)) r ((plan κ).second values q b p)
    have decodes : lowerDecoder r N f R₂ (plan κ) ω₂ c (σ, V₁ κ) = k := not_not.1 decodes
    -- Then the lower procedure finds `V₁` except with probability `δ`. Its fault does not change the ciphertexts `σ`.
    have finds :=
      R₁.recovers _ (hasCirc_lowerCipher cipher (decoder κ ω₂ c) enough (c + (plan κ).Δ₂ (R₂.switch ω₂))) σ (V₁ κ)
    dsimp only at finds
    rw [decodes, cipher_add N r f c _ k] at finds
    refine (finds _ _ ((works κ).lower (R₂.switch ω₂))).trans' (Law.pr_mono _ fun ω₁ fails found => fails ?_)
    simp only [circuit, fault, twoGadgetAttack, ← add_assoc, (works κ).idle _ _ (R₁.depth_switch ω₁)]
    exact (congrArg (fun V => lowerDecoder r N f R₂ (plan κ) ω₂ c (σ, V)) found).trans decodes

end RandomWiring
