import OneWayToHiding.Transform.Decapsulation
import OneWayToHiding.Circuits.Programs

/-! # Step 2: two oracles that differ only at the challenge message

The ideal games with the real key and with a uniform key are a setting for one-way to hiding. The extractor's oracle is the
simulated one, and the crucial queries are those that contain the challenge message. -/

noncomputable section
namespace OneWayToHiding.Attack
open Shared.Quantum RandomFunctions Function
open scoped Classical
variable {a b d : ℕ} {A : Attacker a b} {P : Scheme} {T : Transform P} (X : Attack A T)

/-- Both of her oracles have G(secret) = r, which the reduction does not know. The first also hashes the secret to her key. -/
def setting (pk : P.PK) (secret : P.M) (r : P.R) (G : P.M → P.R) (H : T.Point → T.K) (F : P.C → T.K) (key : T.K) : Setting A where
  toEnvironment := X.simulation pk (P.enc pk secret r) key G H F (· = secret)
  O₀ := X.hashOracle (update G secret r)
    (T.idealHash (update G secret r) (update H (T.accept secret (P.enc pk secret r)) key) F pk secret)
  O₁ := X.hashOracle (update G secret r) (T.idealHash (update G secret r) H F pk secret)
  agree z outside := by
    have other : T.message (X.hash.read z) ≠ some secret := fun h => outside ⟨secret, h, rfl⟩
    have sameG (m) (hm : T.message (X.hash.read z) = some m) : update G secret r m = G m :=
      update_of_ne (fun e : m = secret => other (e ▸ hm)) ..
    have sameH : update H (T.accept secret (P.enc pk secret r)) key (X.hash.read z) = H (X.hash.read z) :=
      update_of_ne (fun e => other (by rw [e, T.message_accept])) ..
    constructor <;> refine X.hashOracle_congr sameG ?_ <;> rw [T.idealHash_congr _ _ _ _ sameG, T.idealHash_eq, ite_eq_right other]
    simp only [Transform.simulatedHash, sameH]

/-- The law of this setting for one public key. -/
def settings (pk : P.PK) : Law (Setting A) :=
  (unif P.M).bind fun secret => (unif P.R).bind fun r => (unif (P.M → P.R)).bind fun G =>
  (unif (T.Point → T.K)).bind fun H => (unif (P.C → T.K)).bind fun F => (unif T.K).map (X.setting pk secret r G H F)

def challenge : Law (Setting A) := P.gen.bind fun k => X.settings k.1

theorem idealGame_eq (real : Bool) (pk : P.PK) :
    X.idealGame real pk = (X.settings pk).ex fun s => A.accepts s.start (if real then s.O₀ else s.O₁) s.side := by
  simp only [idealGame, settings, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun secret => (ex_update secret _).trans (Law.ex_congr _ fun r => Law.ex_congr _ fun G => ?_)
  simp only [outcome, update_self, T.idealHash_challenge]
  cases real
  · rfl
  · simp only [ite_true, Law.ex_const]
    refine (ex_update (T.accept secret (P.enc pk secret r)) _).trans ?_
    simp only [ex_outward (unif T.K), update_self]
    rfl

/-- **Steps 1 and 2,** for one key pair. -/
theorem realGame_sub_le (sparse : UnpredictableSet) (depth : A.circuit.HasQueryDepth d) (k : P.PK × P.SK) :
    |X.realGame true k - X.realGame false k| ≤
      advantage (X.settings k.1) + 16 * d * A.circuit.queries * (P.keyError k + 1 / Nat.card T.Seed) := by
  have ideal : |X.idealGame true k.1 - X.idealGame false k.1| ≤ advantage (X.settings k.1) := by
    rw [idealGame_eq, idealGame_eq, ← Law.ex_sub]; exact Law.abs_ex_le ..
  have real := X.realGame_close true sparse depth k
  have uniform := X.realGame_close false sparse depth k
  rw [abs_le] at *
  constructor <;> linarith [ideal.1, ideal.2, real.1, real.2, uniform.1, uniform.2]

/-- **Her advantage against the transform is at most Δ + ε₀.** -/
theorem ccaAdvantage_le (sparse : UnpredictableSet) (depth : A.circuit.HasQueryDepth d) :
    X.ccaAdvantage ≤ advantage X.challenge + T.errorTerm d A.circuit.queries := by
  refine (P.gen.abs_ex_sub_le (X.realGame_sub_le sparse depth)).trans_eq ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_add, Law.ex_const]; rfl

/-! ## From catching her to attacking the scheme -/

/-- If the ciphertext encrypts the other message, then the secret is unpredictable and any report is a false alarm. -/
theorem reports_le_cpaAdvantage (m₁ : P.M) (reports : Environment A → ℝ) {alarm : ℝ}
    (rare : ∀ ν : Law (Setting A), Unpredictable ν (1 / Nat.card P.M) → (ν.ex fun s => reports s.toEnvironment) ≤ alarm) :
    (X.challenge.ex fun s => reports s.toEnvironment) ≤ P.cpaAdvantage (X.cpaReduction m₁ reports) + alarm := by
  let alone (e : Environment A) : Setting A := ⟨e, e.O, e.O, fun _ _ => ⟨rfl, rfl⟩⟩
  let other : Law (Setting A) :=
    P.gen.bind fun k => (unif P.R).bind fun r => (unif (P.M → P.R)).bind fun G => (unif (T.Point → T.K)).bind fun H =>
    (unif (P.C → T.K)).bind fun F => (unif T.K).bind fun key => (unif P.M).map fun secret =>
      alone (X.simulation k.1 (P.enc k.1 m₁ r) key G H F (· = secret))
  have unknown : Unpredictable other (1 / Nat.card P.M) := by
    refine .mixture fun k => .mixture fun r => .mixture fun G => .mixture fun H => .mixture fun F => .mixture fun key => ?_
    let e := X.simulation k.1 (P.enc k.1 m₁ r) key G H F fun _ => False
    refine .of_fixed (e.start, e.O, e.side) (fun _ => rfl) fun z => ?_
    rw [← mass_unif' ((T.message (X.hash.read z)).getD m₁)]
    exact Law.pr_mono _ fun secret ⟨m, hm, same⟩ => by rw [hm]; exact same.symm
  have games : P.cpaAdvantage (X.cpaReduction m₁ reports) =
      |(X.challenge.ex fun s => reports s.toEnvironment) - other.ex fun s => reports s.toEnvironment| := by
    refine congrArg (fun x => |(X.challenge.ex fun s => reports s.toEnvironment) - x|) (P.gen.ex_congr fun k => ?_)
    show ((unif P.M).ex fun secret => (unif P.R).ex fun r => X.simulate k.1 (P.enc k.1 m₁ r) false (· = secret) reports) = _
    simp only [simulate, ex_inward (unif P.M)]; rfl
  linarith [rare other unknown, (le_abs_self _).trans games.ge]

/-- **The loss of the transform is the loss of the extractor.** -/
theorem ccaAdvantage_le_cpa (sparse : UnpredictableSet) (depth : A.circuit.HasQueryDepth d) (m₁ : P.M) {E : Extractor A}
    {L F : ℝ} (nonneg : 0 ≤ L) (loss : ∀ μ, advantage μ ≤ L * E.finds μ) (alarms : E.FalseAlarms F) :
    X.ccaAdvantage ≤ L * (P.cpaAdvantage (X.cpaReduction m₁ (E.outputs · Set.univ)) + F / Nat.card P.M)
      + T.errorTerm d A.circuit.queries := by
  have caught := (E.finds_le_detects X.challenge).trans
    (X.reports_le_cpaAdvantage m₁ (E.outputs · Set.univ) fun ν h => (alarms ν _ h).trans_eq (mul_one_div ..))
  linarith [X.ccaAdvantage_le sparse depth, loss X.challenge, mul_le_mul_of_nonneg_left caught nonneg]

theorem setting_S (pk secret r G H F key) : (X.setting pk secret r G H F key).S = X.queriesAt secret :=
  Set.ext fun _ => exists_eq_right

/-- An extractor that finds the secret without a test inverts the encryption. -/
theorem finds_eq_owAdvantage {E : Extractor A} (never : E.NeverTests) :
    E.finds X.challenge = P.owAdvantage (X.guessReduction E) := by
  have blind (e : Environment A) (goal) : E.outputs e goal = E.outputs { e with S := ∅ } goal :=
    Law.ex_congr_support _ fun program mem => Program.outputs_of_no_test _ _ _ _ (never program mem) _
  simp only [Extractor.finds, challenge, settings, Law.ex_bind, Law.ex_map, setting_S, Scheme.owAdvantage, guessReduction, simulate]
  iterate 7 refine Law.ex_congr _ fun _ => ?_
  rw [blind, blind (X.simulation ..)]; rfl

end OneWayToHiding.Attack
