import ShannonKEM.ManyKeys.Simulator
import ShannonKEM.ManyKeys.WithoutCorruptions
/-!
# The bound with corruptions

The simulator differs from the attacker only if she hashes the master seed of a user whom she never
corrupts. Until she does so, her run does not depend on that seed.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Function Params Bridge
variable {P : Params} {U S h d : ℕ} (net : Network U S)
attribute [local irreducible] Scheme.Parameters.keyVectors avg

theorem uncorrupted_seed_is_hidden (positive : 0 < h) (E : P.NetworkAttacker U S h d)
    (master : Blocks U) (w : World P U S) (u : Fin U) :
    (unif (Seeds U)).pr (fun s₀ => Injective s₀ ∧
      ⟨.hash, masterInput (s₀ u)⟩ ∈ asked net E (plant s₀ master w) ∧
      ⟨.corrupt, net.userIndex u⟩ ∉ asked net E (plant s₀ master w)) ≤ 1 / 2 ^ 384 / h * E.cost := by
  rw [unif_pi fun _ : Fin U => MasterSeed]
  refine (Law.ex_pi_update _ u _).trans_le (Law.ex_le_const _ fun s₀ => ?_)
  -- The world in which only the blocks of the other users are planted.
  let others : World P U S := { w with
    masterSeed := s₀
    H := extend (fun v : {v // v ≠ u} => masterInput (s₀ v)) (fun v => master v) w.H }
  refine le_trans (Law.pr_mono (unif MasterSeed) ?_) (pr_asked_le (I := P.networkQueries h d)
    (net.oracles others) _ .hash masterInput (by positivity) (pr_masterInput_le · positive) E.steps
    (.start (uncurry w.user ⧺ uncurry w.ciphertext)))
  rintro s ⟨distinct, hashed, uncorrupted⟩
  rw [update_self] at hashed
  have inputs : Injective fun v => P.masterInput (update s₀ u s v) := masterInput_injective.comp distinct
  have old (v : {v // v ≠ u}) : P.masterInput (update s₀ u s v) = masterInput (s₀ v) := by
    rw [update_of_ne v.2]
  by_contra unguessed
  suffices same : asked net E others = asked net E (plant (update s₀ u s) master w) from
    unguessed (show _ ∈ asked net E others from same ▸ hashed)
  refine (same_run (net.oracles others) (net.oracles (plant (update s₀ u s) master w)) _ _ ?_).2
  rintro ⟨k, q⟩ left right
  cases k with
  | hash =>
    change extend (fun v : {v // v ≠ u} => P.masterInput (s₀ v)) (fun v => master v) w.H q =
      extend (fun v => P.masterInput (update s₀ u s v)) master w.H q
    by_cases listed : ∃ v : {v // v ≠ u}, P.masterInput (s₀ v) = q
    · obtain ⟨v, rfl⟩ := listed
      have different : Injective fun v : {v // v ≠ u} => P.masterInput (s₀ v) :=
        fun v v' e => Subtype.ext (inputs ((old v).trans (e.trans (old v').symm)))
      rw [different.extend_apply _ _ v, ← old v, inputs.extend_apply _ _ v.1]
    · refine (extend_apply' _ _ _ listed).trans (extend_apply' _ _ _ ?_).symm
      rintro ⟨v, rfl⟩
      obtain rfl | other := eq_or_ne v u
      · exact unguessed (by rwa [update_self] at left)
      · exact listed ⟨⟨v, other⟩, (old ⟨v, other⟩).symm⟩
  | corrupt =>
    change extend net.userIndex s₀ 0 q = extend net.userIndex (update s₀ u s) 0 q
    by_cases listed : ∃ v, net.userIndex v = q
    · obtain ⟨v, rfl⟩ := listed
      rw [net.userIndex.injective.extend_apply, net.userIndex.injective.extend_apply,
        update_of_ne (by rintro rfl; exact uncorrupted right)]
    · rw [extend_apply' _ _ _ listed, extend_apply' _ _ _ listed]
  | _ => rfl

theorem simulator_is_faithful (positive : 0 < h) (E : P.NetworkAttacker U S h d) (master : Blocks U)
    (w : World P U S) : (unif (Seeds U)).pr (fun s₀ => Injective s₀ ∧
      ¬ (net.Accepts E (plant s₀ master w) ↔ AcceptsWithoutGuessing net E (plant s₀ master w))) ≤
      U * (1 / 2 ^ 384 / h * E.cost) := by
  refine (Law.pr_mono _ fun s₀ ⟨distinct, differs⟩ => ?_).trans ((Law.pr_exists_le_card_mul_const _
    (uncorrupted_seed_is_hidden net positive E master w)).trans_eq (by rw [Fintype.card_fin]))
  by_contra unguessed
  exact differs ⟨fun accepts => ⟨accepts, fun s tested hashed =>
    unguessed ⟨net.recipient s, distinct, hashed, (accepts.2 s tested).2.2⟩⟩, And.left⟩

/-- **The general bound of Theorem 18.1(b)**, from its form in `ClassicalSecurity.lean`. -/
theorem generalBoundWithCorruptions {L : ManyKeyLevel} {Y : ParameterSet} (proved : Proved L Y) :
    L.GeneralBoundWithCorruptions := by
  intro WA rangeA WB rangeB hardA hardB U S net hU hS N V X h d hh price E
  obtain ⟨⟨room, key⟩, -, ⟨-, overhead, perCiphertext, perKey⟩, gates, queries⟩ := proved.numbers
  obtain ⟨rangeA, hardA⟩ := proved.hard rangeA hardA
  obtain ⟨rangeB, hardB⟩ := proved.hard rangeB hardB
  obtain ⟨_, length⟩ := exists_keyLength key
  obtain ⟨_, admissible, same⟩ := exists_coding proved.theorems room X
  have nonneg := perStep_nonneg L WA WB U V N h
  have positive : 0 < h := by omega
  -- The master seeds change the game very little.
  refine advantage_le X net.recipient proved.fits (.of_bounds proved.theorems.messages_are_decodable)
    (by positivity) _ (fun s₀ master w => AcceptsWithoutGuessing net E (plant s₀ master w))
    (fun s₀ distinct => ?_) fun master w =>
      (simulator_is_faithful net (by omega) E master w).trans (by gcongr; omega)
  have charge : Y.encryptionGates + 2 ^ 20 + Y.encryptionQueries * (h + 2 ^ 13) + 1 +
      (L.params.digestGates + 2) + Nat.card (Fin L.params.ℓA × Fin L.params.k) +
      3 * Nat.card (Layout L.params) + 3 * (h + 2 ^ 13) ≤ d := by
    simp only [ManyKeyLevel.price, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, gates,
      queries] at price ⊢
    linarith
  let T := E.cost + 3 + U * 2 ^ 12 + 2 ^ Y.constants.lgG + S * (2 ^ Y.constants.s + d + L.params.κ * h) +
    U * 2 ^ (Y.constants.u + 1)
  have total : T ≤ L.networkCost U S E.cost h d := by
    simp only [T, ManyKeyLevel.networkCost, pow_succ _ Y.constants.u]
    nlinarith [Nat.mul_le_mul_left S perCiphertext, Nat.mul_le_mul_left U perKey]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 total) (by positivity)) le_rfl)
  rw [mul_add (T : ℝ), add_assoc (G := ℝ)]
  -- The bound holds for all weights `p`, and the best ones give the square roots.
  refine proved.le_perStep positive (by positivity) fun p => ?_
  refine (drawn_advantage_le length X same net.recipient
    (fun master w => AcceptsWithoutGuessing net E (plant s₀ master w))
    (ε := T * ((dimensions L.params).advantagePerStep Y.constants p WA WB U V N h + U / 2 ^ 325) +
      S * S / 2 ^ 317) fun rest => ?_).trans_eq ?_
  -- The attacker becomes one of the general game.
  · obtain ⟨M, cost, run⟩ := exists_simulator (h := h + 2 ^ 13) net length proved.fits.message.2 distinct
      hU E rest (2 * Nat.card Empty + 2 ^ 12)
    have recipients : Nat.card {u // ∃ s, s ∈ net.targets ∧ net.recipient s = u} = V :=
      Nat.subtype_card _ fun _ => Finset.mem_image
    have targets : Nat.card {s // s ∈ net.targets} = N := Nat.subtype_card _ fun _ => Iff.rfl
    have few : N ≤ 2 ^ 64 := (card_finset_fin_le _).trans hS
    -- The security argument enters here: the first half of `classical_security_with_corruptions`.
    have bound := ((proved.theorems.secure_with_corruptions admissible).1 WA WB p rangeA rangeB
      ⟨hardA, hardB⟩ 0 Empty (fun _ => digestOf X) U S V N net.userIndex net.index net.recipient
      (· ∈ net.targets) h _ _ _ d _ M (fun _ _ e => net.userIndex.injective e)
      (fun _ _ e => net.index.injective e) recipients.le targets.le hh le_rfl
      ((proved.theorems.encryption_circuit admissible).1 0 _)
      ((Specification.specified_digest _ (general L.params) Empty _).2 _ _ _ (digestCost X)) charge
      cost).trans_eq (ite_eq_left few)
    have game (real) := corruptionGame_eq_viewPr (n := (dimensions L.params).keyBlocks)
      (general L.params) (digestOf X) id net.recipient real _ _ _ M _ run
    exact (congrArg₂ (fun a b => |a - b|) (game True) (game False)).ge.trans bound
  · simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
      sq, mul_add, add_assoc]

end ShannonKEM.KEM.ManyKeys
