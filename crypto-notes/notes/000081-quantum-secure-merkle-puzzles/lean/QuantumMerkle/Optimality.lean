import QuantumMerkle.Statements
import QuantumMerkle.DecisionTrees
import QuantumMerkle.Quantum.Guessing
import MerkleOptimal.Corollaries

/-! # The exponent 2 cannot be improved

By the theorem of Barak and Mahmoody, `O(n²)` classical queries find the key of parties who make `n` queries. That theorem is
imported from the project `merkle-optimal-ideal-cipher`. It remains to see that our parties are parties in its sense, that a quantum
eavesdropper can run a classical one, and that an eavesdropper who finds the key can tell it from a uniform string. -/

noncomputable section
namespace QuantumMerkle
open Cryptography Shared.Quantum
variable {b n : ℕ} {L : Lengths} {P : BitProtocol b L}

/-- Decision trees for the three steps of `P`, with `n` queries for each party. -/
structure Trees (P : BitProtocol b L) (n : ℕ) where
  (coinsA coinsB : ℕ)
  send : Str coinsA → QueryAlg (Str L.query) (Str b) (Str L.first × Str L.memory)
  reply : Str L.first → Str coinsB → QueryAlg (Str L.query) (Str b) (Str L.second × Str b)
  finish : Str L.memory → Str L.second → QueryAlg (Str L.query) (Str b) (Str b)
  gen_eq : ∀ H, (P H).gen = law fun coins => (send coins).run H
  encaps_eq : ∀ first H, (P H).encaps first = law fun coins => (reply first coins).run H
  decaps_eq : ∀ memory second H, (P H).decaps memory second = some ((finish memory second).run H)
  alice_atMost : ∀ coins second, ((send coins).bind fun r => finish r.2 second).AtMost n
  bob_atMost : ∀ first coins, (reply first coins).AtMost n

theorem Programs.Run.nonempty_trees {π : Programs} {parameters : List ℕ} {time : ℕ} (run : π.Run parameters P n time) :
    Nonempty (Trees P n) := by
  obtain ⟨coinsA, coinsB, q₁, q₂, t₁, t₂, total, -, pos, -, steps⟩ := run
  obtain ⟨send, send_few, gen_eq⟩ := exists_trees_of_draws pos bits_append_bits_injective fun H => (steps H).1
  choose reply reply_few encaps_eq using fun first =>
    exists_trees_of_draws pos bits_append_bits_injective fun H => (steps H).2.1 first
  choose key decaps_eq computes using fun H => (steps H).2.2
  choose finish finish_few outputs using fun memory second =>
    (hasQueries_of_computes pos (computes · memory second)).map (Function.invFun (bits (a := b)))
  refine ⟨coinsA, coinsB, send, reply, finish, gen_eq, encaps_eq, fun memory second H => ?_,
    fun coins second => ((send_few coins).bind fun r => finish_few r.2 second).mono total, reply_few⟩
  rw [decaps_eq, outputs]
  exact congrArg some (Function.leftInverse_invFun bits_injective _).symm

namespace Trees
variable (T : Trees P n)

/-- The same protocol in the general model, where all messages have one type. Each message is the pair of our two messages, with
zeros for what is not yet sent. -/
def general : OracleProtocol (Str L.query) (Str b) (Str T.coinsA) (Str T.coinsB) (Str L.first × Str L.second) (Str b) where
  secretA := unif _
  secretB := unif _
  messages := 2
  sayA coins _ := (T.send coins).map fun r => (r.1, 0)
  sayB coins said := (T.reply (said.getLastD 0).1 coins).map fun r => ((said.getLastD 0).1, r.1)
  keyA coins said := (T.send coins).bind fun r => T.finish r.2 (said.getLastD 0).2
  keyB coins said := (T.reply (said.getLastD 0).1 coins).map Prod.snd

section
attribute [local simp] general OracleProtocol.withOracle Cryptography.Protocol.transcript Cryptography.Protocol.history
  Cryptography.Protocol.next

/-- A party repeats its earlier queries when it computes its key, and a repeated query is free. -/
theorem budget_general (world) {q : ℕ} (le : n ≤ q) : T.general.Budget world q q := by
  classical
  intro H _ alice _ bob _
  constructor
  · refine le_trans (Finset.card_le_card fun x => ?_)
      (((T.alice_atMost alice ((T.reply ((T.send alice).run H).1 bob).run H).1).mono le).card_le H)
    simp [OracleProtocol.askedA, List.range_succ]
  · refine le_trans (Finset.card_le_card fun x => ?_) (((T.bob_atMost ((T.send alice).run H).1 bob).mono le).card_le H)
    simp [OracleProtocol.askedB, List.range_succ]

theorem loss_general (Eve) : MerkleOptimal.loss T.general (randomOracle _ _) Eve =
    1 - P.error - (randomOracle _ _).ex fun H => (P H).session.pr fun r => Eve [(r.1.1, 0), r.1] H = r.2 := by
  refine congrArg₂ (1 - · - ·) (Law.ex_congr _ fun H => ?_) (Law.ex_congr _ fun H => ?_) <;>
    simp only [Cryptography.Protocol.error, KEM.error, KEM.session, T.gen_eq, T.encaps_eq, Law.pr_eq, Law.ex_bind, Law.ex_map,
      ex_law] <;>
    exact Law.ex_congr _ fun alice => Law.ex_congr _ fun bob => by simp [T.decaps_eq]

end

/-- Parties who make no queries behave alike under all oracles. -/
theorem session_eq (T : Trees P 0) (H H' : Str L.query → Str b) : (P H).session = (P H').session := by
  have alice (coins) : (T.send coins).run H = (T.send coins).run H' := QueryAlg.run_congr <| by
    have := (T.alice_atMost coins 0).length_le H'
    simp_all
  have bob (first coins) : (T.reply first coins).run H = (T.reply first coins).run H' := QueryAlg.run_congr <| by
    have := (T.bob_atMost first coins).length_le H'
    simp_all
  simp only [KEM.session, T.gen_eq, T.encaps_eq, alice, bob]

include T in
/-- **The theorem of Barak and Mahmoody**, for our protocols: a classical eavesdropper with `O(n²)` queries finds Bob's key as
often as Alice does, up to `δ`. -/
theorem exists_eavesdropper {δ : ℝ} (pos : 0 < δ) (le : δ ≤ 1) :
    ∃ Eve : Str L.first × Str L.second → QueryAlg (Str L.query) (Str b) (Str b),
      (∀ messages, (Eve messages).AtMost (⌈42 / δ⌉₊ * n ^ 2)) ∧
      1 - P.error - δ ≤ (randomOracle _ _).ex fun H => (P H).session.pr fun r => (Eve r.1).run H = r.2 := by
  obtain ⟨Eve, few, wins⟩ := MerkleOptimal.usual_random_oracle _ _ _ _ δ (le_max_right n 1) (le_max_right n 1) pos le _ _ _ _
    T.general (T.budget_general _ (le_max_left n 1))
  rw [loss_general, sub_le_comm] at wins
  obtain rfl | one := n.eq_zero_or_pos
  · -- The oracle plays no part, so Eve answers her own queries from the function that suits her best.
    obtain ⟨G, best⟩ := (randomOracle _ _).exists_ex_le fun H => (P H).session.pr fun r => (Eve [(r.1.1, 0), r.1]).run H = r.2
    refine ⟨fun m => .ret ((Eve [(m.1, 0), m]).run G), by simp, wins.trans (best.trans_eq ?_)⟩
    simp only [T.session_eq _ G, QueryAlg.run, Law.ex_const]
  · refine ⟨fun m => Eve [(m.1, 0), m], fun _ => (few _).mono (Nat.floor_le_of_le ?_), wins⟩
    rw [max_eq_left one, Nat.cast_mul, Nat.cast_pow]
    calc (42 * n * n / δ : ℝ) = 42 / δ * n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _

include T in
/-- A quantum eavesdropper can run the classical one, and compare the key that it finds with the challenge. -/
theorem le_of_secure {δ ε : ℝ} (pos : 0 < δ) (le : δ ≤ 1) (secure : P.Secure (⌈42 / δ⌉₊ * n ^ 2) ε) :
    1 - P.error - 1 / 2 ^ b - δ ≤ ε := by
  obtain ⟨Eve, few, wins⟩ := T.exists_eavesdropper pos le
  choose quantumEve queries outputs using fun messages =>
    HasQueryAlgorithm.of_queryAlg (fun H : Str L.query → Str b => H) (few messages)
  have loses := secure.ex_prob_key_le quantumEve queries
  simp only [outputs, Law.pr_pure, ← Law.pr_eq] at loses
  linarith

end Trees

theorem exponent_is_optimal : ExponentIsOptimal := by
  refine fun δ pos => ⟨⌈42 / min δ 1⌉₊, fun π parameters b L P n time ε run secure => ?_⟩
  linarith [run.nonempty_trees.some.le_of_secure (lt_min pos one_pos) (min_le_right δ 1) secure, min_le_left δ 1]

end QuantumMerkle
