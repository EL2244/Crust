import WorstCaseEquivalence.Scheme.Test
import WorstCaseEquivalence.Scheme.Efficiency
import WorstCaseEquivalence.Circuits.TwoModels
import Shared.Cryptography.Spaces

/-! An attacker gives a test that costs little more than the attacker: a small circuit, or a machine with polynomial time. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Filter Scheme Shared

/-! ## The challenger's part -/

theorem exists_dealer : ∃ coins : ∀ n, KeyMatrix n → Law (Deal n), PPT coins ∧
    ∀ n A, Close (1 / 2 ^ n ^ 2) (coins n A) (deal A) := by
  have approx : PApprox (ext enc KeyMatrix) fun p => deal p.2 := by unfold deal; ptime
  obtain ⟨coins, sample, close⟩ := approx.exists_sample (k := fun p => p.1 ^ 2) (by ptime)
  exact ⟨fun n A => coins ⟨n, A⟩, ppt_iff.2 sample, fun n A => close ⟨n, A⟩⟩

/-- Encrypting the chosen message takes polynomially many gates. -/
theorem exists_reply_circuit : ∃ size : ℕ → ℕ, PolyBounded size ∧
    ∀ n, HasCirc (fun p : Deal n × (F2 → Str n) => fillIn p.1.2.1 (p.2 p.1.2.2)) (size n) :=
  (PTime.hasCirc (e := enc) (f := fun n (p : Deal n × (F2 → Str n)) => fillIn p.1.2.1 (p.2 p.1.2.2)) (by ptime) (by ptime)
    (by ptime)).imp fun _ h => ⟨polyBounded_of_pbound h.1, h.2⟩

theorem polyBounded_len (X : ℕ → Type) [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))]
    (h : PSpace enc X := by ptime) : PolyBounded fun n => len (X n) := polyBounded_of_pbound h.idx.pbound_card

/-- A circuit that plays the attacker gives a circuit for the test. -/
theorem exists_test_circuit : ∃ extra : ℕ → ℕ, PolyBounded extra ∧ ∀ᶠ n in atTop, ∀ (M : CircuitModel) (B : Behavior n) play S,
    B.IsPlayedBy play → M.Has play S → ∃ T : Test n, Separates T |B.success - 1 / 2| ∧ M.Has T (S + extra n) := by
  obtain ⟨coins, sample, close⟩ := exists_dealer
  obtain ⟨size, _, dealer⟩ := sample.hasRandomCirc
  have := polyBounded_len KeyMatrix
  have := polyBounded_len Deal
  refine ⟨fun n => 13 * size n + 4 * len (KeyMatrix n) + 12 * len (Deal n) + 21, by fun_prop,
    testWith_separates.mono fun n separates M B play S plays circuit => ⟨_, separates B _ _ (close n) plays, ?_⟩⟩
  have compare : HasCirc (fun p : Deal n × F2 => (if p.2 = p.1.2.2 then 1 else 0 : F2)) 1 :=
    IsProj.op (fun x y => if x = y then 1 else 0) (by fun_prop) (by fun_prop)
  refine M.mono (M.bind (M.ofClassical (dealer n)) (M.andThen circuit (M.ofClassical (hasRandomCirc_pure compare)))) ?_
  rw [len_prod (α := Deal n), len_F2]
  dsimp only
  omega

/-! ## Classical attackers -/

namespace Attacker
variable {n : ℕ} (A : Attacker n)

def behavior : Behavior n where
  guessesOne pk reply := ((A.choose pk).bind fun r => A.guess (r.2, reply r.1)).pr (· = 1)
  isProbability _ _ := ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩
  asksOnce pk := ⟨fun μ c => (A.choose pk).ex fun r => if r.1 = μ then (A.guess (r.2, c)).pr (· = 1) else 0, fun reply => by
    simp [← Law.ex_sum]⟩

theorem success_behavior : A.behavior.success = A.success (scheme n) := by
  refine Law.ex_congr _ fun ⟨pk, _⟩ => ?_
  unfold Behavior.wins
  simp only [behavior, ex_unif_F2, enc_eq, Law.ex_map, Law.pr_bind, pr_bit_zero, Law.ex_div_const, Law.ex_add, Law.ex_sub,
    Law.ex_const, Law.ex_comm (blank pk) (A.choose pk)]

/-- The two stages, with the challenger's reply in between. -/
def play (v : Deal n) : Law F2 := (A.choose v.1).bind fun r => A.guess (r.2, fillIn v.2.1 (r.1 v.2.2))

theorem plays : A.behavior.IsPlayedBy A.play := fun _ _ _ => rfl

/-- **Lemma 6.3 for circuits.** -/
theorem exists_test : ∃ extra : ℕ → ℕ, PolyBounded extra ∧ ∀ᶠ n in atTop, ∀ (A : Attacker n) S, A.HasSize S →
    ∃ T : Test n, Separates T A.advantage ∧ classicalCircuits.Has T (3 * S + extra n) := by
  obtain ⟨size, hsize, reply⟩ := exists_reply_circuit
  obtain ⟨extra, hextra, test⟩ := exists_test_circuit
  refine ⟨fun n => size n + extra n, hsize.add hextra, test.mono fun n test A S ⟨choose, guess⟩ => ?_⟩
  have between := (IsProj.id.snd.snd.hasCirc (s := 0)).prodMk
    ((reply n).comp_proj (f := fun p : Deal n × (F2 → Str n) × Str A.memory => (p.1, p.2.1)) (by fun_prop))
  have circuit := hasRandomCirc_andThen (hasRandomCirc_comp (t := 0) choose IsProj.id.fst.hasCirc)
    (hasRandomCirc_comp guess between)
  rw [advantage, ← success_behavior, ← add_assoc]
  exact test classicalCircuits _ _ _ A.plays (circuit.mono (by omega))

/-- **Lemma 6.3 for machines.** -/
theorem exists_uniform_test : ∃ n₀, ∀ A : ∀ p : ℕ × List Bool, Attacker p.1, (PPT fun p => (A p).choose) →
    (PPT fun p => (A p).guess) →
    ∃ T : ∀ p : ℕ × List Bool, Test p.1, PPT T ∧ ∀ p, n₀ ≤ p.1 → Separates (T p) (A p).advantage := by
  obtain ⟨coins, sample, close⟩ := exists_dealer
  obtain ⟨n₀, separates⟩ := eventually_atTop.1 testWith_separates
  refine ⟨n₀, fun A choose guess => ⟨fun p => testWith (coins p.1) (A p).play, ?_, fun p large => ?_⟩⟩
  · unfold testWith play
    efficient [sample.call, choose.call, guess.call]
  · rw [advantage, ← success_behavior]
    exact separates _ large _ _ _ (close _) (A p).plays

end Attacker
end WorstCaseEquivalence
