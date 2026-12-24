import OneWayToHiding.Transform.Challenge

/-! # A deterministic scheme lets the reduction simulate both oracles

Fix a key pair that never errs. The secret is then the only message that encrypts to the challenge c, which gives the test.
And the simulation uses F(c) only as the hash of the secret. So giving her the key F(c) is the first oracle, and giving her
an independent key is the second. -/

noncomputable section
namespace OneWayToHiding.Attack
open Shared.Quantum RandomFunctions Function
open scoped Classical
variable {a b d : ℕ} {A : Attacker a b} {P : Scheme} {T : Transform P} (X : Attack A T)

theorem realGame_mem (real : Bool) (k : P.PK × P.SK) : 0 ≤ X.realGame real k ∧ X.realGame real k ≤ 1 := by
  constructor
  · iterate 5 refine Law.ex_nonneg _ _ fun _ => ?_
    exact outcomeProb_nonneg ..
  · iterate 5 refine Law.ex_le_const _ fun _ => ?_
    exact (IsIsometry.isState_mulVec (Circuit.isUnitary_op ..) (X.start_isState ..)).outcomeProb_le_one _

variable [Subsingleton P.R]

section Perfect
variable {pk : P.PK} (perfect : ∀ m m' r r', P.enc pk m r = P.enc pk m' r' → m = m') (secret : P.M) (r : P.R) (G : P.M → P.R)
include perfect

/-- To set the hash of the secret to `v` is to set F(c) to `v` in the simulation. -/
theorem simulation_update (H : T.Point → T.K) (F : P.C → T.K) (key v : T.K) :
    X.simulation pk (P.enc pk secret r) key G H (update F (P.enc pk secret r) v)
        (fun m => ∃ r', P.enc pk m r' = P.enc pk secret r) =
      let s := X.setting pk secret r G (update H (T.accept secret (P.enc pk secret r)) v) F key
      { s.toEnvironment with O := s.O₁ } := by
  have same (m) : P.enc pk m r = P.enc pk secret r ↔ m = secret := ⟨perfect _ _ _ _, fun h => h ▸ rfl⟩
  have test : (fun m => ∃ r', P.enc pk m r' = P.enc pk secret r) = (· = secret) :=
    funext fun m => propext ⟨fun ⟨_, h⟩ => perfect _ _ _ _ h, fun h => ⟨r, h ▸ rfl⟩⟩
  have decaps : X.decapsOracle (P.enc pk secret r) (update F (P.enc pk secret r) v) = X.decapsOracle (P.enc pk secret r) F :=
    congrArg X.decaps.oracle (funext fun c => by by_cases h : c = P.enc pk secret r <;> simp [h])
  have hash : T.simulatedHash G H pk (update F (P.enc pk secret r) v) =
      T.idealHash G (update H (T.accept secret (P.enc pk secret r)) v) F pk secret := funext fun x => by
    obtain rfl : G = fun _ => r := Subsingleton.elim ..
    rw [T.idealHash_eq]
    by_cases challenge : x = T.accept secret (P.enc pk secret r)
    · simp [challenge, Transform.simulatedHash, T.message_accept]
    rcases hx : T.message x with _ | m
    · simp [Transform.simulatedHash, hx, challenge]
    · by_cases hm : m = secret <;> simp [Transform.simulatedHash, hx, challenge, hm, update_apply, same]
  rw [test]
  simp only [setting, simulation, decaps, hash, Subsingleton.elim (update G secret r) G]

omit secret r G in
theorem findsWithBoth_settings (E : Extractor A) : E.findsWithBoth (X.settings pk) =
    (unif P.M).ex fun secret => (unif P.R).ex fun r => X.findReduction E pk (P.enc pk secret r) secret := by
  simp only [Extractor.findsWithBoth, settings, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun secret => Law.ex_congr _ fun r => ?_
  simp only [findReduction, ex_unif_bool, simulate, Law.ex_div_const, Law.ex_add, ite_true, Bool.false_eq_true, ite_false,
    Law.ex_const]
  rw [add_comm]
  refine congrArg₂ (fun x y : ℝ => (x + y) / 2) (Law.ex_congr _ fun G => ?uniform) (Law.ex_congr _ fun G => ?real)
  case uniform =>
    refine ((ex_update (T.accept secret (P.enc pk secret r)) _).trans (Law.ex_comm ..)).trans (Law.ex_congr _ fun H => ?_)
    refine Eq.trans ?_ (ex_update (P.enc pk secret r) _).symm
    refine Law.ex_congr _ fun v => Law.ex_congr _ fun F => Law.ex_congr _ fun key => ?_
    exact congrArg₂ E.outputs (X.simulation_update perfect secret r G H F key v).symm (X.setting_S ..)
  case real =>
    refine Law.ex_congr _ fun H => Eq.trans ((Law.ex_comm ..).trans ?_) (ex_update (P.enc pk secret r) _).symm
    refine Law.ex_congr _ fun key => Law.ex_congr _ fun F => ?_
    rw [update_self]
    exact congrArg₂ E.outputs (X.simulation_update perfect secret r G H F key key).symm (X.setting_S ..)

end Perfect

/-- A key pair of a deterministic scheme either has the error 1, which covers any advantage, or never errs. -/
theorem ccaAdvantage_le_ow (sparse : UnpredictableSet) (depth : A.circuit.HasQueryDepth d) {E : Extractor A} {L : ℝ}
    (nonneg : 0 ≤ L) (loss : ∀ μ, advantage μ ≤ L * E.findsWithBoth μ) :
    X.ccaAdvantage ≤ L * P.owAdvantage (X.findReduction E) + P.error + 16 * d * A.circuit.queries / Nat.card T.Seed := by
  suffices each : ∀ k, |X.realGame true k - X.realGame false k| ≤
      L * ((unif P.M).ex fun m => (unif P.R).ex fun r => X.findReduction E k.1 (P.enc k.1 m r) m) + P.keyError k +
        16 * d * A.circuit.queries / Nat.card T.Seed by
    refine (P.gen.abs_ex_sub_le each).trans_eq ?_
    rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_const]; rfl
  intro k
  by_cases errs : ∃ m r, P.dec k.2 (P.enc k.1 m r) ≠ some m
  · obtain ⟨m, r, wrong⟩ := errs
    have always : 1 ≤ P.keyError k :=
      (Law.pr_eq_one _ fun r' => Subsingleton.elim r r' ▸ wrong).ge.trans (P.le_keyError k m)
    have found : 0 ≤ (unif P.M).ex fun m => (unif P.R).ex fun r => X.findReduction E k.1 (P.enc k.1 m r) m := by
      iterate 7 refine Law.ex_nonneg (unif _) _ fun _ => ?_
      exact E.outputs_nonneg ..
    have seed : (0 : ℝ) ≤ 16 * d * A.circuit.queries / Nat.card T.Seed := by positivity
    obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (X.realGame_mem true k) (X.realGame_mem false k)
    rw [abs_le]
    constructor <;> linarith [mul_nonneg nonneg found]
  · simp only [not_exists, ne_eq, not_not] at errs
    have never : P.keyError k = 0 := by simp [Scheme.keyError, errs]
    have bound := X.realGame_sub_le sparse depth k
    rw [never, zero_add, mul_one_div] at bound
    rw [← X.findsWithBoth_settings fun m m' r r' h => Option.some.inj (by rw [← errs m r, h, errs])]
    linarith [loss (X.settings k.1)]

end OneWayToHiding.Attack
