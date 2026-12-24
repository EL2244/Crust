import MerkleKeySize.Definitions
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Basic

/-!
# The definitions mean what they should

The attackers of `Definitions` are deterministic decision trees of bounded depth. Here we show that nothing is lost by this,
that a key which looks uniform is hard to find, that an encryption scheme is a KEM, and that four small schemes meet and fail
the conditions that they should.

That the hypotheses of the lower bounds can be met is `merkle_puzzles` and `exists_quadratic_security`, in `Merkle`.
-/

noncomputable section
namespace MerkleKeySize.KEM
open Cryptography

variable {PK CT Key Ω : Type} {E : KEM PK CT Key}

/-- An attacker may toss coins, and need keep to its budget only when the answers come from an oracle. -/
theorem breakable_of_randomized [Nonempty Key] (coins : Law Ω) (Eve : Ω → E.Attacker) {T : ℕ}
    (bounded : ∀ ω pk ct O, ((Eve ω pk ct).asked O).length ≤ T) : E.Breakable T (coins.ex fun ω => E.success (Eve ω)) := by
  obtain ⟨ω, best⟩ := coins.exists_ex_le fun ω => E.success (Eve ω)
  choose tree depth same using fun pk ct => HasQueries.of_length_le (bounded ω pk ct)
  exact ⟨tree, depth, by simpa only [success, same] using best⟩

/-- Security holds against randomized attackers, even if they also draw their budget at random. -/
theorem HasSecurity.randomized [Fintype Key] [Nonempty Key] {bits : ℝ} (secure : E.HasSecurity bits) (coins : Law Ω)
    (Eve : Ω → E.Attacker) (T : Ω → ℕ) (pos : ∀ ω, 1 ≤ T ω)
    (bounded : ∀ ω pk ct O, ((Eve ω pk ct).asked O).length ≤ T ω) :
    (coins.ex fun ω => E.success (Eve ω)) ≤ (coins.ex fun ω => T ω) / 2 ^ bits + 1 / Fintype.card Key := by
  rw [← Law.ex_div_const, ← coins.ex_const (1 / _), ← Law.ex_add]
  refine coins.ex_mono fun ω => ?_
  obtain ⟨tree, depth, wins⟩ := breakable_of_randomized (Law.pure ()) (fun _ => Eve ω) fun _ => bounded ω
  exact wins.trans (secure _ tree (pos ω) depth)

/-- Coins do not help a distinguisher either. -/
theorem Withstands.randomized [Finite Key] [Nonempty Key] {q ε : ℝ} (secure : E.Withstands q ε) (coins : Law Ω)
    (D : Ω → E.Distinguisher) {T : ℕ} (few : T ≤ q) (bounded : ∀ ω pk ct k O, ((D ω pk ct k).asked O).length ≤ T) :
    |(coins.ex fun ω => E.session.pr fun s => (D ω s.pk s.ct s.sharedKey).run s.oracle = true) -
      coins.ex fun ω => (unif Key).ex fun k => E.session.pr fun s => (D ω s.pk s.ct (some k)).run s.oracle = true| ≤ ε := by
  refine coins.abs_ex_sub_le_const fun ω => ?_
  choose tree depth same using fun pk ct k => HasQueries.of_length_le (bounded ω pk ct k)
  simpa only [advantage, same] using secure T tree few depth

/-- An attacker that finds the shared key can also tell it from a random one. -/
theorem Withstands.le_of_breakable [Fintype Key] [Nonempty Key] {q ε p : ℝ} (secure : E.Withstands q ε) {T : ℕ} (few : T ≤ q)
    (breaks : E.Breakable T p) : p ≤ ε + 1 / Fintype.card Key := by
  classical
  obtain ⟨Eve, bounded, wins⟩ := breaks
  have advantage := le_of_abs_le
    (secure T (fun pk ct challenge => (Eve pk ct).map fun guess => challenge = some guess) few fun _ _ _ => (bounded ..).map _)
  have chance : ((unif Key).ex fun k => E.session.pr fun s => k = (Eve s.pk s.ct).run s.oracle) = 1 / Fintype.card Key :=
    (Law.ex_comm ..).trans ((E.session.ex_congr fun _ => pr_unif_eq _).trans (Law.ex_const ..))
  simp only [QueryAlg.run_map, decide_eq_true_eq, Option.some.injEq, chance] at advantage
  exact wins.trans (sub_le_iff_le_add.1 advantage)

/-! ## Encryption -/

variable {Q R A B SK Message : Type} [Finite Q] [Finite R] [Nonempty R] [Finite A] [Nonempty A] [Finite B] [Nonempty B]
  [Finite Message] [Nonempty Message] (gen : A → QueryAlg Q R (PK × SK)) (encrypt : PK → Message → B → QueryAlg Q R CT)
  (decrypt : SK → CT → QueryAlg Q R (Option Message))

/-- A public-key encryption scheme, used on a random message. -/
abbrev ofEncryption : KEM PK CT Message where
  Point := Q
  Value := R
  AliceCoins := A
  BobCoins := Message × B
  SecretKey := SK
  gen := gen
  enc pk ω := (encrypt pk ω.1 ω.2).map (·, some ω.1)
  dec := decrypt

/-- The parties make the same queries as before. -/
theorem queries_ofEncryption {W : ℕ}
    (alice : ∀ O r ct, ((gen r).asked O).length + ((decrypt ((gen r).run O).2 ct).asked O).length ≤ W)
    (bob : ∀ O pk m ω, ((encrypt pk m ω).asked O).length ≤ W) : (ofEncryption gen encrypt decrypt).QueriesAtMost W :=
  ⟨fun O r ct => by simpa [aliceQueries] using alice O r ct, fun O pk ω => by simpa using bob O pk ω.1 ω.2⟩

/-- The probability that `read` recovers a random message from the oracle, the two keys and the ciphertext. -/
def recovers (read : (Q → R) → PK × SK → CT → Option Message) : ℝ :=
  (randomOracle Q R).ex fun O => (unif A).ex fun r => (unif (Message × B)).pr fun ω =>
    some ω.1 = read O ((gen r).run O) ((encrypt ((gen r).run O).1 ω.1 ω.2).run O)

/-- Agreement is the probability that Alice decrypts. -/
theorem agreement_ofEncryption :
    (ofEncryption gen encrypt decrypt).agreement = recovers gen encrypt fun O keys ct => (decrypt keys.2 ct).run O :=
  (randomOracle Q R).ex_congr fun O => (unif A).ex_congr fun r => (unif (Message × B)).pr_congr fun ω => by simp [Agree]

/-- Success is the probability that Eve decrypts. -/
theorem success_ofEncryption (Eve : PK → CT → QueryAlg Q R Message) :
    (ofEncryption gen encrypt decrypt).success Eve = recovers gen encrypt fun O keys ct => some ((Eve keys.1 ct).run O) :=
  (randomOracle Q R).ex_congr fun O => (unif A).ex_congr fun r => (unif (Message × B)).pr_congr fun ω => by simp

/-! ## Small schemes -/

variable (Key) [Fintype Key] [Nonempty Key]

/-- Bob sends the key in the clear. -/
abbrev inTheClear : KEM Unit Key Key where
  Point := Unit
  Value := Unit
  AliceCoins := Unit
  BobCoins := Key
  SecretKey := Unit
  gen _ := .ret ((), ())
  enc _ k := .ret (k, some k)
  dec _ ct := .ret (some ct)

/-- It never fails, but it has at most one bit of security, and its key is told from a uniform one without a query. -/
theorem inTheClear_is_insecure [Nontrivial Key] :
    (inTheClear Key).failure = 0 ∧ (∀ bits, (inTheClear Key).HasSecurity bits → bits ≤ 1) ∧
      ¬(inTheClear Key).Withstands 0 (1 / 3) := by
  have wins : (inTheClear Key).success (fun _ ct => .ret ct) = 1 := by simp [success, session, Law.pr]
  have guess : (1 : ℝ) / Fintype.card Key ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Fintype.one_lt_card)
  refine ⟨by simp [failure, agreement, session, Agree, Law.pr], fun bits secure => ?_, fun secure => ?_⟩
  · have := secure 1 (fun _ ct => .ret ct) le_rfl fun _ _ => QueryAlg.atMost_ret _
    rw [wins, Nat.cast_one] at this
    have := (le_div_iff₀ (show (0 : ℝ) < 2 ^ bits by positivity)).1 (show 1 / 2 ≤ 1 / (2 : ℝ) ^ bits by linarith)
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 (by rw [Real.rpow_one]; linarith)
  · have := secure.le_of_breakable (T := 0) (by simp) ⟨fun _ ct => .ret ct, fun _ _ => QueryAlg.atMost_ret _, wins.ge⟩
    linarith

/-- Bob sends the key in the clear once in `n` runs. -/
abbrev leaky (n : ℕ) [NeZero n] : KEM Unit (Option Key) Key where
  Point := Unit
  Value := Unit
  AliceCoins := Unit
  BobCoins := Fin n × Key
  SecretKey := Unit
  gen _ := .ret ((), ())
  enc _ ω := .ret (if ω.1 = 0 then some ω.2 else none, some ω.2)
  dec _ ct := .ret ct

/-- Without a query, Eve does better than to guess. The scheme still has `lg n` bits of security. -/
theorem leaky_hasSecurity [Nontrivial Key] (n : ℕ) [NeZero n] :
    (∃ p, 1 / (Fintype.card Key : ℝ) < p ∧ (leaky Key n).Breakable 0 p) ∧ (leaky Key n).HasSecurity (Real.logb 2 n) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have wins (Eve : (leaky Key n).Attacker) : (leaky Key n).success Eve = (unif _).ex fun O => (unif Unit).ex fun _ =>
      (unif (Fin n × Key)).pr fun ω => some ω.2 = some ((Eve () (if ω.1 = 0 then some ω.2 else none)).run O) := rfl
  refine ⟨?_, fun T Eve pos _ => ?_⟩
  · obtain ⟨k⟩ := ‹Nonempty Key›
    have guess : (1 : ℝ) / Fintype.card Key < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast Fintype.one_lt_card)
    refine ⟨1 / Fintype.card Key + (1 - 1 / Fintype.card Key) * (1 / n), lt_add_of_pos_right _ (mul_pos (by linarith) (by positivity)),
      fun _ ct => .ret (ct.getD k), fun _ _ => QueryAlg.atMost_ret _,
      (Law.const_le_ex _ fun O => Law.const_le_ex _ fun r => ?_).trans_eq (wins _).symm⟩
    have leak : (unif (Fin n)).pr (· = 0) = 1 / n := by rw [pr_unif_eq, Fintype.card_fin]
    rw [pr_unif_prod, ← leak, Law.pr, ← Law.ex_const_mul, ← (unif (Fin n)).ex_const (1 / Fintype.card Key), ← Law.ex_add]
    refine Law.ex_mono _ fun i => ?_
    by_cases h : i = 0 <;> simp [h, pr_unif_eq]
  · rw [Real.rpow_logb two_pos (by norm_num) n0, wins]
    refine Law.ex_le_const _ fun O => Law.ex_le_const _ fun r => ?_
    refine (Law.pr_le_add _ (F := fun ω => ω.1 = 0) (G := fun ω => ω.2 = (Eve () none).run O) fun ω wins => ?_).trans ?_
    · by_cases h : ω.1 = 0
      exacts [.inl h, .inr (by simpa [h] using wins)]
    · rw [pr_unif_fst (· = 0), pr_unif_snd (· = _), pr_unif_eq, pr_unif_eq, Fintype.card_fin]
      gcongr
      exact_mod_cast pos

/-- Nobody says anything, and nobody outputs a key. -/
abbrev silent : KEM Unit Unit Key where
  Point := Unit
  Value := Unit
  AliceCoins := Unit
  BobCoins := Unit
  SecretKey := Unit
  gen _ := .ret ((), ())
  enc _ _ := .ret ((), none)
  dec _ _ := .ret none

/-- There is no key to find, so the lower bounds have to ask for agreement. Two outputs `⊥` do not count. -/
theorem silent_always_fails : (silent Key).failure = 1 ∧ ∀ bits, (silent Key).HasSecurity bits :=
  ⟨by simp [failure, agreement, session, Agree, Law.pr], fun bits T Eve _ _ =>
    le_of_eq_of_le (b := 0) (by simp [success, session, Law.pr]) (by positivity)⟩

/-- Alice hashes a hash. -/
abbrev chain : KEM Unit Unit Key where
  Point := Fin 3
  Value := Fin 3
  AliceCoins := Unit
  BobCoins := Unit
  SecretKey := Unit
  gen _ := .ask 0 fun y => .ask y fun _ => .ret ((), ())
  enc _ _ := .ret ((), none)
  dec _ _ := .ret none

/-- She makes two queries, but they do not lie in a set of two points that is fixed in advance. -/
theorem chain_is_adaptive : (chain Key).QueriesAtMost 2 ∧ ¬(chain Key).NonAdaptiveAlice 2 := by
  refine ⟨⟨fun _ _ _ => by simp [aliceQueries], fun _ _ _ => by simp⟩, fun fixed => ?_⟩
  obtain ⟨S, small, covers⟩ := fixed ()
  obtain rfl : S = Finset.univ := Finset.eq_univ_of_forall fun y => covers (fun _ => y) () y (by simp [aliceQueries])
  simp at small

end MerkleKeySize.KEM
