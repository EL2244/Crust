import NoisyXor.Statements
import NoisyXor.Coins
import NoisyXor.Route
import NoisyXor.Conclusion.Corollaries
import Shared.Quantum.Circuits.Indist

/-! # The theorems (Section 11)

`Route` leads from a hard predicate to public keys. What is left is to bring each assumption to the start of that route. The
statements about coins and dice are proved in `Coins`. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

theorem SomePredicateIsHard.publicKeys {V : Attackers} {hardness : Hardness} :
    SomePredicateIsHard V hardness → V.PublicKeysExist hardness :=
  fun ⟨_, _, _, _, _, works, hd, varies, hard⟩ => works.of_predicate hd varies hard

/-! ## Any predicate -/

theorem any_predicate : AnyPredicate := fun _ _ _ _ _ hd varies hard =>
  constructionWorks_classical.of_predicate hd varies hard.classical

theorem any_predicate_any_attackers : AnyPredicateAnyAttackers := fun _ _ _ _ d _ _ hd varies hard =>
  (hard.some hd (fun _ => le_rfl) (stretch_le d) varies).publicKeys

theorem from_one_wayness : FromOneWayness := fun _ _ _ _ _ oneWay => oneWay.some.publicKeys

theorem from_noisy_outputs : FromNoisyOutputs := fun _ _ _ _ _ _ _ _ _ varies hs hμ rates hard =>
  (hard.some_of_noise varies hs hμ rates).publicKeys

/-! ## Noisy 3-XOR -/

/-- Theorem 1.1 is Corollary 5.2(b) for the sum of three bits. This sum changes when all three are complemented, so only
the secret itself counts as a solution. -/
theorem three_xor_in_both_models : ThreeXorInBothModels := fun V model ε μ hε nonneg rate => by
  have odd {n : ℕ} {x' x : Str n} (same : SameKey (withNoise μ fun z : Str 3 => ∑ j, z j) x' x) : x' = x :=
    same.resolve_right fun ⟨even, _⟩ => absurd ((withNoise_eq_iff nonneg rate _ _).1 (even 0)) (by decide)
  have mono (n S S' : ℕ) (le : S' ≤ S) (h : V.SecretHidden model ε μ n S) : V.SecretHidden model ε μ n S' :=
    fun _ A hA => h _ A (hA.mono le)
  have both {hardness : Hardness} (hard : hardness.Holds fun u => V.SecretHidden model ε μ (2 ^ u)) :
      V.PublicKeysExist hardness := by
    refine from_noisy_outputs V hardness model 3 1 (fun z => ∑ j, z j) (1 + ε) μ (fun _ => μ) (by decide) (by linarith) rate
      (fun _ => ⟨nonneg, le_rfl⟩) (.inl (hard.imp ?_))
    filter_upwards [eventually_ge_atTop 1] with u pos S hard A hA
    have half : inversePower 1 u ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos ((le_self_pow₀ one_le_two (by omega)).trans (pow_one _).ge)
    exact (Law.ex_mono _ fun q => Law.pr_mono _ fun _ => odd).trans ((hard inferInstance A hA).trans (by linarith))
  exact ⟨fun hard => both (holds_polynomial hard), fun δ hδ hard => both (holds_subexponential hδ mono hard)⟩

theorem main_theorem : MainTheorem := fun ε μ hε nonneg rate =>
  have hidden {S : ℕ → ℕ} (hard : SecretIsHard ε μ S) :
      ∀ᶠ n in atTop, Attackers.classical.SecretHidden .any ε μ n (S n) :=
    Eventually.mono hard fun _ hard _ => (Attackers.classical_success_iff _ Prod.fst (fun q x => x = q.2) _).2 hard
  have ⟨polynomial, subexponential⟩ := three_xor_in_both_models .classical .any ε μ hε nonneg rate
  ⟨fun hard => polynomial fun c => hidden (hard c), fun δ hδ hard => subexponential δ hδ (hidden hard)⟩

theorem quantum_main_theorem : QuantumMainTheorem := fun gates advice finite ε μ hε nonneg rate =>
  have hidden {S : ℕ → ℕ} (hard : SecretIsQuantumHard gates advice ε μ S) :
      ∀ᶠ n in atTop, (Attackers.quantum gates finite advice).SecretHidden .any ε μ n (S n) :=
    Eventually.mono hard fun _ hard _ _ hA => hard.success_le hA
  have ⟨polynomial, subexponential⟩ := three_xor_in_both_models (.quantum gates finite advice) .any ε μ hε nonneg rate
  ⟨fun hard => polynomial fun c => hidden (hard c), fun δ hδ hard => subexponential δ hδ (hidden hard)⟩

/-! ## The three parts of the proof -/

theorem paritiesAreHard_of_gates {G : GateSet} {hardness : Hardness} {κ d : ℕ} {μ : ℝ} (hκ : 0 < κ) (nonneg : 0 ≤ μ)
    (rate : μ < 1 / 2) (hd : 0 < d) (parities : hardness.Allows (HardParities G κ μ d)) : ParitiesAreHard hardness κ μ d :=
  ⟨hκ, nonneg, rate, hd, Hardness.Allows.holds (parities.imp fun _ _ hard D hD => hard D hD.with)⟩

theorem predicate_gives_parities : PredicateGivesParities := fun _ _ P hd varies =>
  let ⟨κ, μ, hκ, nonneg, rate, toParities⟩ := parities_of_predicate P varies hd
  ⟨κ, μ, fun _ model hard => paritiesAreHard_of_gates hκ nonneg rate (by omega)
    (hard.classical.step (toParities noGates model))⟩

theorem parities_are_weakest : ParitiesAreWeakest := fun _ _ _ _ oneWay =>
  let ⟨G, model, _, d, P, _, hd, varies, hard⟩ := oneWay.some
  let ⟨κ, μ, hκ, nonneg, rate, toParities⟩ := parities_of_predicate P varies hd
  ⟨κ, μ, 2 * d, paritiesAreHard_of_gates hκ nonneg rate (by omega) (hard.step (toParities G model))⟩

theorem parities_give_generator_and_hint : ParitiesGiveGeneratorAndHint := by
  rintro hardness κ μ d ⟨hκ, nonneg, rate, hd, hard⟩
  have parities : hardness.Allows (HardParities noGates κ μ d) :=
    (hard.allows fun _ _ _ _ le h D hD => h D (hD.mono le)).imp fun _ _ => indistWith_noGates.2
  refine ⟨Hardness.Allows.holds ?_, Hardness.Allows.holds ?_⟩
  · exact (parities.step (generator_of_parities hd one_pos)).imp fun _ _ =>
      Exists.imp fun _ secure => Attackers.classical_indist_iff.2 (indistWith_noGates.1 (secure.mono le_rfl (by simp)))
  · refine (hint_of_parities hκ hd nonneg rate parities).step (.of_same_length 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with u pos L hard solved
    refine hard ?_
    rw [show 1 * (L + u) = L + (u - 1) + 1 by omega, pow_succ 2]
    exact hintSolved_of_solveHints (Nat.two_pow_pos _) (solved.mono L.two_pow_pos (two_pow_le (by omega)))

theorem from_noisy_generators : FromNoisyGenerators := fun V hardness k d μ hd nonneg rate generators hint => by
  obtain ⟨G, works, weak, hint⟩ := generators.exists_gates hint
  obtain ⟨e, he, publicKeys⟩ :=
    works.of_generator (k + k) (d := 2 * d) (μ := 2 * μ * (1 - μ)) (by omega) (by nlinarith) (by nlinarith)
  exact publicKeys hardness (weak.step (generator_of_weak hd nonneg (by linarith) he)) hint

end NoisyXor
