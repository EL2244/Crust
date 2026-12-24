import ConstantNoise.Examples.Machine
import ConstantNoise.Main

/-!
# Checks on the game

The security theorem is about something. Decaps exists, attackers of a given cost exist, and some program of enormous cost
wins the game (`brute_force_wins`). It reads the hash functions on all short inputs and looks the answer up in a table. So it
is only the cost that stops an attacker.
-/

noncomputable section
namespace ConstantNoise.Examples
open Classical Parameters

/-- The specification of Decaps can be met. -/
theorem decaps_exists : ∃ decaps, IsDecaps decaps := by
  refine ⟨fun H sk ct => if h : ∃ m, m ∈ matching H sk ct then reencrypt H sk ct h.choose else none, fun H sk ct => ?_⟩
  by_cases h : ∃ m, m ∈ matching H sk ct
  exacts [.inl ⟨_, h.choose_spec, dite_eq_left h⟩, .inr ⟨dite_eq_right h, fun unique => h unique.exists⟩]

/-! ## A small attacker and its cost -/

/-- Ask the given oracles in turn, on an empty query array, and output 0. -/
def askAll : List QueryName → Strategy Query
  | [] => .output 0
  | name :: names => .ask ((gameOracles name).query 0) fun _ => askAll names

theorem runs_askAll (names : List QueryName) {program : List (Instruction QueryName)} {start M : ℕ} {m : Memory}
    (text : names.map .query ++ [.ret] <+: program.drop start) (below : MemoryBelow M [start] m)
    (query : m.read queryArray = 0) (output : m.read outputArray = 0) :
    Runs gameOracles program (M + (names.map fun name => (gameOracles name).answerLength).sum) [start] m
      ((names.map fun name => (gameOracles name).cost).sum + 1) (askAll names) := by
  induction names generalizing start M m with
  | nil =>
    rw [askAll, ← output]
    exact Runs.step (i := .ret) (T := 0) (next := fun _ => .output (m.read outputArray)) below (text_cons text).1
      fun _ => .halt (below_mono below (by simp))
  | cons name names ih =>
    obtain ⟨first, rest⟩ := text_cons text
    simp only [askAll, List.map_cons, List.sum_cons]
    rw [← query, ← Nat.add_assoc M, Nat.add_assoc _ _ 1]
    exact Runs.step (next := fun _ => askAll names) (below_mono below (by omega)) first fun x =>
      ih rest (below_write below answerArray _ x) ((read_write_of_ne (by decide)).trans query)
        ((read_write_of_ne (by decide)).trans output)

/-- An attacker asks for a challenge, has a string decapsulated, and takes one hash block. It pays for the hash block,
for halting and for its four lines. -/
theorem attackers_exist (U : ℕ) :
    Attacker.Within (U := U) (fun _ => askAll [.challenge, .decaps, .hash .shake128 0 0]) (153600 + 1 + 4) 1 1 where
  program :=
    ⟨_, [.query .challenge, .query .decaps, .query (.hash .shake128 0 0), .ret], 153600 + 1, by norm_num, fun pk =>
      runs_askAll [.challenge, .decaps, .hash .shake128 0 0] (List.prefix_refl _)
        (below_write below_blank inputArray (bitLength (Fin U → PublicKey)) (tape pk))
        (read_write_of_ne (by decide)) (read_write_of_ne (by decide))⟩
  decaps := by simp [askAll, gameOracles, Strategy.AsksAtMost]
  challenges := by simp [askAll, gameOracles, Strategy.AsksAtMost]

/-! ## Reading the random oracles -/

/-- The hash functions that have the given bits of `H`, and zeros elsewhere. -/
def onlyBits (bits : List (Shake × List F2 × ℕ)) (H : Hash) : Hash := fun f x p => if (f, x, p) ∈ bits then H f x p else 0

/-- Ask for these bits, one hash block for each. -/
def readBits : List (Shake × List F2 × ℕ) → (Hash → F2) → Strategy Query
  | [], guess => .output (tape (guess 0))
  | (f, x, p) :: bits, guess => .ask (.hash f x (p / f.blockLength + 1)) fun block =>
    readBits bits fun H => guess fun f' x' p' => if (f', x', p') = (f, x, p) then block (p % f.blockLength) else H f' x' p'

theorem mod_blockLength_lt (f : Shake) (p : ℕ) : p % f.blockLength < f.blockLength := Nat.mod_lt p (by cases f <;> decide)

variable {bits : List (Shake × List F2 × ℕ)} {guess : Hash → F2}

theorem run_readBits {U c : ℕ} (H : Hash) (decaps) (challenges : Fin U → Fin c → _) (earlier : List Query) :
    (readBits bits guess).run (fun earlier q => .pure (answer H decaps challenges earlier q)) earlier =
      .pure (tape (guess (onlyBits bits H))) := by
  induction bits generalizing guess earlier with
  | nil => rfl
  | cons bit bits ih =>
    obtain ⟨f, x, p⟩ := bit
    rw [readBits, Strategy.run, Law.pure_bind, ih]
    congr 3
    funext f' x' p'
    by_cases same : (f', x', p') = (f, x, p)
    · cases same
      simp [onlyBits, answer, tape_take, mod_blockLength_lt, Nat.div_add_mod']
    · simp only [onlyBits, same, List.mem_cons, false_or, ite_false]

theorem readBits_asksAtMost {kind : Query → Prop} (h : ∀ f x j, ¬ kind (.hash f x j)) :
    (readBits bits guess).AsksAtMost kind 0 := by
  induction bits generalizing guess with
  | nil => trivial
  | cons bit bits ih => simp only [readBits, Strategy.AsksAtMost, h, ite_false, ih, implies_true]

theorem isTree_readBits : IsTree gameOracles (readBits bits guess) := by
  induction bits generalizing guess with
  | nil => exact .output _
  | cons bit bits ih =>
    obtain ⟨f, x, p⟩ := bit
    obtain ⟨d, digits, number⟩ : ∃ (d : ℕ) (digits : Str d), p / f.blockLength + 1 = 2 ^ d + num digits := by
      generalize p / f.blockLength = j
      have lo := Nat.log2_self_le j.add_one_ne_zero
      have hi := Nat.lt_log2_self (n := j + 1)
      exact ⟨(j + 1).log2, bin _ (j + 1 - 2 ^ (j + 1).log2), by rw [Complexity.num_bin (by omega)]; omega⟩
    refine .ask (.hash f x.length d) ((x.get : Str x.length), digits) (fun s e => ?_) (fun block => ?_) fun _ => ih
    · simp only [ofBits_prod, ofBits_str, bitLength_array, bitLength_F2, mul_one, Prod.mk.injEq] at e
      simp only [gameOracles, e, number, List.ofFn_get]
    · rw [tape_take, ite_eq_left (c := _ < (gameOracles _).answerLength) (mod_blockLength_lt f p)]

/-- Enc looks at finitely many bits of the hash functions. -/
theorem exists_bits_for_encrypt : ∃ bits, ∀ H, encrypt (onlyBits bits H) = encrypt H := by
  obtain ⟨B, large⟩ : ∃ B, 10 ^ 8 ≤ B := ⟨_, le_rfl⟩
  obtain ⟨bits, mem⟩ : ∃ bits : List (Shake × List F2 × ℕ), ∀ f x p, x.length < B → p < B → (f, x, p) ∈ bits :=
    ⟨(Finset.univ (α := Shake × (Σ l : Fin B, Str l) × Fin B)).toList.map fun q => (q.1, List.ofFn q.2.1.2, q.2.2.val),
      fun f x p hx hp => List.mem_map.2 ⟨(f, ⟨⟨_, hx⟩, x.get⟩, ⟨p, hp⟩), by simp, by simp⟩⟩
  refine ⟨bits, fun H => ?_⟩
  have same {α β : Type} [Format α] [Format β] [LawfulFormat α] [LawfulFormat β] (f) (a : α)
      (short : bitLength α + bitLength β < 10 ^ 8) : (ofBits (onlyBits bits H f (toBits a)) : β) = ofBits (H f (toBits a)) :=
    ofBits_congr fun i hi => ite_eq_left (mem _ _ _ (by rw [length_toBits]; omega) (by omega))
  have chains (ξ i j) : chainBlock (onlyBits bits H) ξ i j = chainBlock H ξ i j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [chainBlock, chainBlock, ih]; exact same _ _ (by simp)
  have hashes : keyHash (onlyBits bits H) = keyHash H ∧ matrixA (onlyBits bits H) = matrixA H ∧
      innerCode (onlyBits bits H) = innerCode H ∧ publicString (onlyBits bits H) = publicString H ∧
      senderSecrets (onlyBits bits H) = senderSecrets H ∧ senderCoins (onlyBits bits H) = senderCoins H := by
    unfold keyHash matrixA innerCode publicString senderSecrets senderCoins Hash.shake128 Hash.shake256
    simp (disch := simp [k_eq, L_eq]) only [same, and_self]
  unfold encrypt
  simp only [hashes, matrixM, slow, tag, chainEnd, chains]

/-! ## Recognizing a real challenge -/

/-- Some message encrypts to this ciphertext and key. -/
def Genuine (H : Hash) (pk : PublicKey) (r : Ciphertext × SharedKey) : Prop := ∃ m, encrypt H pk r.1.1 m = some r

/-- Ask for one challenge, read the hash functions, and see whether the challenge is genuine. -/
def bruteForce (bits : List (Shake × List F2 × ℕ)) : Attacker 1 := fun pk => .ask (.challenge 0 0) fun x =>
  let challenge : F2 × Ciphertext × SharedKey := ofBits x
  readBits bits fun H => if challenge.1 = 1 ∧ Genuine H (pk 0) challenge.2 then 1 else 0

theorem bruteForce_within : ∃ T, (bruteForce bits).Within T 0 1 := by
  have tree (pk) : IsTree gameOracles (bruteForce bits pk) := by
    refine .ask .challenge ((0, 0) : Str 64 × Str 64) (fun s e => ?_) (fun x => ?_) fun _ => isTree_readBits
    · simp only [ofBits_prod, ofBits_str, bitLength_array, bitLength_F2, mul_one, Prod.mk.injEq] at e
      simp only [gameOracles, e]
      simp [num]
    · have : (ofBits (tape (x.take (gameOracles .challenge).answerLength)) : F2 × Ciphertext × SharedKey) = ofBits x :=
        ofBits_congr fun i hi => by
          rw [bitLength_prod, bitLength_F2] at hi
          rw [tape_take, gameOracles, ite_eq_left hi]
      simp only [this]
  obtain ⟨T, program⟩ := every_tree_has_a_program tree
  refine ⟨T, program, fun pk => ?_, fun pk => ?_⟩
  · rw [bruteForce, Strategy.AsksAtMost, ite_eq_right (by simp)]
    exact fun _ => readBits_asksAtMost (by simp)
  · rw [bruteForce, Strategy.AsksAtMost, ite_eq_left ⟨0, 0, rfl⟩]
    exact ⟨Nat.one_pos, fun _ => readBits_asksAtMost (by simp)⟩

/-- The probability that the one challenge of the real or the random game is genuine. -/
def genuineChance (oracle : Law Hash) (real : Bool) : ℝ :=
  oracle.ex fun H => (unif SecretKey).ex fun sk => (unif (Str 512)).ex fun z => (unif SharedKey).pr fun random =>
    ∃ r, encaps H (publicKey H sk) z = some r ∧ Genuine H (publicKey H sk) (r.1, if real then r.2 else random)

theorem ofBits_flagged {α : Type} [Format α] [LawfulFormat α] (r : Option α) (f : α → α) (P : α → Prop) :
    (ofBits (flagged (r.map f)) : F2 × α).1 = 1 ∧ P (ofBits (flagged (r.map f)) : F2 × α).2 ↔ ∃ a, r = some a ∧ P (f a) := by
  cases r with
  | none => exact iff_of_false (fun h => zero_ne_one h.1) (by simp)
  | some a => simp [flagged]

theorem pr_bruteForce (enough : ∀ H, encrypt (onlyBits bits H) = encrypt H) (decaps) (oracle : Law Hash) (real : Bool) :
    (oracle.bind (game decaps (bruteForce bits) 1 real)).pr (· = 1) = genuineChance oracle real := by
  have single {α : Type} [Finite α] [Nonempty α] (φ : (Fin 1 → α) → ℝ) : (unif _).ex φ = (unif α).ex fun a => φ fun _ => a :=
    (ex_unif_equiv (Equiv.funUnique (Fin 1) α).symm φ).symm
  simp only [game, Law.pr_bind, single, genuineChance]
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun sk => Law.ex_congr _ fun z => Law.ex_congr _ fun random => ?_
  have first (b : F2) : tape b 0 = b := rfl
  simp only [bruteForce, Strategy.run, Law.pure_bind, run_readBits, Law.pr_map, Law.pr_pure, first]
  congr 1
  rw [eq_iff_iff]
  simp only [answer, Nat.lt_one_iff, and_self, dite_true, ofBits_flagged, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  simp only [Genuine, enough]

/-- A real challenge is genuine, unless Encaps has no output. -/
theorem le_genuineChance (decaps) (oracle : Law Hash) : 1 ≤ genuineChance oracle true + exchangeError decaps oracle := by
  simp only [genuineChance, exchangeError, ← Law.ex_add]
  refine Law.const_le_ex _ fun H => Law.const_le_ex _ fun sk => ?_
  rw [Law.pr_not, ← sub_le_iff_le_add, sub_sub_cancel]
  refine Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun z ⟨ct, K, sent, _⟩ => (Law.pr_eq_one _ fun _ => ⟨_, sent, ?_⟩).ge
  obtain ⟨salt, m, e⟩ : ∃ salt m, encrypt H (publicKey H sk) salt m = some (ct, K) := ⟨_, _, sent⟩
  obtain ⟨y, -, same⟩ := Option.map_eq_some_iff.1 e
  obtain rfl : salt = ct.1 := congrArg (·.1.1) same
  exact ⟨m, e⟩

/-- A random key is hardly ever that of one of the 2^130 messages. -/
theorem genuineChance_le (oracle : Law Hash) : genuineChance oracle false ≤ 0.001 := by
  refine Law.ex_le_const _ fun H => Law.ex_le_const _ fun sk => Law.ex_le_const _ fun z => ?_
  generalize publicKey H sk = pk
  let key (m : Message) : SharedKey := ((encaps H pk z).bind fun r => encrypt H pk r.1.1 m).elim 0 Prod.snd
  calc _ ≤ (unif SharedKey).pr fun random => ∃ m, random = key m :=
        Law.pr_mono _ fun K ⟨r, sent, m, e⟩ => ⟨m, by simp only [key]; rw [sent, Option.bind_some, e]; rfl⟩
    _ ≤ Fintype.card Message * (1 / Fintype.card SharedKey) :=
        Law.pr_exists_le_card_mul_const _ fun m => (pr_unif_eq (key m)).le
    _ ≤ 0.001 := by norm_num

/-- Some program, of a large cost, wins the game with one challenge and no decapsulation query. -/
theorem brute_force_wins {decaps} (valid : IsDecaps decaps) :
    ∃ (T : ℕ) (A : Attacker 1), A.Within T 0 1 ∧ ∃ B₀, ∀ B ≥ B₀, 0.99 ≤ advantage decaps A 1 (randomOracle B) := by
  obtain ⟨bits, enough⟩ := exists_bits_for_encrypt
  obtain ⟨T, within⟩ := bruteForce_within (bits := bits)
  refine ⟨T, _, within, (correctness decaps valid).imp fun B₀ error B large => le_trans ?_ (le_abs_self _)⟩
  have tiny := (error B large).trans_le
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-117.7 : ℝ) ≤ -(10 : ℕ) by norm_num))
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast] at tiny
  rw [pr_bruteForce enough, pr_bruteForce enough]
  linarith [le_genuineChance decaps (randomOracle B), genuineChance_le (randomOracle B)]

end ConstantNoise.Examples
