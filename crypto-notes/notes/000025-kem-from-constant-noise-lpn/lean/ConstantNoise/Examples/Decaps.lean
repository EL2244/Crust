import ConstantNoise.Examples.Game

/-!
# Checks on decapsulation

The definitions notice a broken Decaps. One that rejects everything does not meet the specification, and one
that also accepts a ciphertext with a changed bit loses the game to a program of seven lines.
-/

noncomputable section
namespace ConstantNoise.Examples

/-- Rejecting everything does not meet the specification. -/
theorem rejecting_is_not_decaps : ¬ IsDecaps fun _ _ _ => none := fun valid => by
  obtain ⟨B, error⟩ := correctness _ valid
  refine (error B le_rfl).not_ge ((Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)).trans ?_)
  exact Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => (Law.pr_eq_one _ fun _ => by simp).ge

/-- Change the first bit of a ciphertext. -/
def flip (ct : Ciphertext) : Ciphertext := (ct.1 + Pi.single 0 1, ct.2)

/-- Try the ciphertext with its first bit changed, and then the ciphertext itself. -/
def lenient (decaps : Hash → SecretKey → Ciphertext → Option SharedKey) (H : Hash) (sk : SecretKey) (ct : Ciphertext) :
    Option SharedKey := (decaps H sk (flip ct)).or (decaps H sk ct)

/-- Ask for a challenge, have it decapsulated with its first bit changed, and compare the first bits of the two keys. -/
def flipper : Attacker 1 := fun _ => .ask (.challenge 0 0) fun x => .ask (.decaps 0 (flip (ofBits (x.drop 1)))) fun y =>
  .output (tape (x (1 + bitLength Ciphertext) + y 1 + 1))

theorem flip_flip (ct : Ciphertext) : flip (flip ct) = ct :=
  Prod.ext (by simp only [flip, add_assoc]; simp [← Pi.single_add, show (1 : F2) + 1 = 0 from rfl]) rfl

theorem flip_ne (ct : Ciphertext) : ct ≠ flip ct := fun h => by
  simpa [flip] using congrFun (congrArg Prod.fst h) 0

theorem ofBits_flip {s s' : Tape} (first : s' 0 = s 0 + 1) (rest : ∀ i < bitLength Ciphertext, 0 < i → s' i = s i) :
    (ofBits s' : Ciphertext) = flip (ofBits s) := by
  rw [bitLength_prod] at rest
  refine Prod.ext (funext fun i => ?_) (ofBits_congr fun i hi => rest _ (Nat.add_lt_add_left hi _) (by simp))
  simp only [flip, ofBits_prod, ofBits_str, Pi.add_apply, Tape.take_apply]
  by_cases zero : i = 0
  · simpa [zero] using first
  · rw [Pi.single_eq_of_ne zero, add_zero]
    exact rest i (by have := i.2; simp; omega) (Fin.pos_iff_ne_zero.2 zero)

section
variable {program : List (Instruction QueryName)} {M M' T line : ℕ} {m : Memory}

theorem runs_query {name q next} (below : MemoryBelow M [line] m) (text : program[line]? = some (.query name))
    (asks : (gameOracles name).query (m.read queryArray) = q)
    (rest : ∀ x, MemoryBelow (M + (gameOracles name).answerLength) [line + 1]
      (m.write answerArray (gameOracles name).answerLength x) →
      Runs gameOracles program M' [line + 1] (m.write answerArray (gameOracles name).answerLength x) T (next x))
    (le : M ≤ M' := by omega) : Runs gameOracles program M' [line] m ((gameOracles name).cost + T) (.ask q next) :=
  asks ▸ .step (i := .query name) (below_mono below (Nat.succ_le_succ le)) text fun x => rest x (below_write below _ _ x)

theorem runs_compute {f l z o a i b j A} (below : MemoryBelow M [line] m)
    (text : program[line]? = some (.compute f l (.fixed z o) (.fixed a i) (.fixed b j)))
    (rest : ∀ y, (y = fun t => f (m.read ⟨a, [], i⟩ t) (m.read ⟨b, [], j⟩ t)) →
      MemoryBelow (M + l) [line + 1] (m.write ⟨z, [], o⟩ l y) →
      Runs gameOracles program M' [line + 1] (m.write ⟨z, [], o⟩ l y) T A) (le : M ≤ M' := by omega) :
    Runs gameOracles program M' [line] m (max 1 l + T) A :=
  .step (next := fun _ => A) (below_mono below (Nat.succ_le_succ le)) text fun _ => rest _ rfl (below_write below _ _ _)

end

/-- It pays for copying the ciphertext, for four more operations and for its seven lines. -/
theorem flipper_within : flipper.Within (bitLength Ciphertext + 4 + 7) 1 1 where
  decaps := by simp [flipper, Strategy.AsksAtMost]
  challenges := by simp [flipper, Strategy.AsksAtMost]
  program := by
    obtain ⟨L, hL⟩ : ∃ L, L = bitLength Ciphertext := ⟨_, rfl⟩
    have long : 1 ≤ L := by rw [hL, sizes.2]; omega
    have length : (gameOracles .challenge).answerLength = 1 + (L + 256) :=
      congrArg (1 + ·) (bitLength_prod.trans (congrArg₂ _ hL.symm rfl))
    refine ⟨2 + bitLength (Fin 1 → PublicKey) + (gameOracles .challenge).answerLength + L + 1 + 1 +
        (gameOracles .decaps).answerLength + 1,
      [.query .challenge, .compute (fun x _ => x) L (.fixed 1 64) (.fixed 2 1) (.fixed 2 1),
        .compute (fun x _ => x + 1) 1 (.fixed 1 64) (.fixed 1 64) (.fixed 1 64),
        .compute (fun x _ => x) 1 (.fixed 4 0) (.fixed 2 (1 + L)) (.fixed 2 0), .query .decaps,
        .compute (fun x y => x + y + 1) 1 (.fixed 3 0) (.fixed 4 0) (.fixed 2 1), .ret],
      0 + (max 1 L + (max 1 1 + (max 1 1 + (0 + (max 1 1 + (1 + 0)))))),
      Nat.cast_le.2 (by simp only [List.length]; omega), fun pk => ?_⟩
    have start := below_write below_blank inputArray (bitLength (Fin 1 → PublicKey)) (tape pk)
    refine runs_query (name := .challenge) start rfl ?_ fun x below => ?_
    · rw [read_write_of_ne (by decide)]
      simp [gameOracles, num, Memory.read]
    refine runs_compute below rfl fun _ copy below => runs_compute below rfl fun _ change below =>
      runs_compute below rfl fun _ keep below => runs_query (name := .decaps) below rfl ?_ fun y below => ?_
    · refine congrArg₂ Query.decaps ?_ (ofBits_flip ?_ fun i short pos => ?_)
      · simp [num, Memory.read, Memory.write, queryArray, answerArray, inputArray, Nat.not_le.2 (Fin.is_lt _)]
      · simp [Memory.read, Memory.write, queryArray, answerArray, change, copy, length, Nat.lt_of_succ_le long]
      · rw [← hL] at short
        simp [Memory.read, Memory.write, queryArray, answerArray, copy, length, short, show ¬ 64 + i < 65 by omega,
          show i < L + 256 by omega]
    refine runs_compute below rfl fun _ compare below => .step (i := .ret) (next := fun _ => .output _) below rfl fun _ =>
      Eq.mp (congrArg (fun y => Runs _ _ _ _ _ _ (.output y)) (funext fun t => ?_))
        (.halt (below_mono below (by simp only [List.length]; omega)))
    cases t with
    | zero => simp [Instruction.effect, Memory.read, Memory.write, outputArray, answerArray, compare, keep, length, ← hL,
        show (gameOracles .decaps).answerLength = 257 from rfl, show ∀ b : F2, tape b 0 = b from fun _ => rfl]
    | succ t =>
      rw [tape_of_le _ (Nat.le_add_left 1 t)]
      simp [Instruction.effect, Memory.read, Memory.write, outputArray, answerArray, inputArray]

/-- What the attacker outputs. -/
def verdict (H : Hash) (decaps : Ciphertext → Option SharedKey) (challenge : Option (Ciphertext × SharedKey)) : F2 :=
  flagged challenge (1 + bitLength Ciphertext) + answer H (fun _ : Fin 1 => decaps) (fun _ (_ : Fin 1) => challenge)
    [.challenge 0 0] (.decaps 0 (flip (ofBits ((flagged challenge).drop 1)))) 1 + 1

theorem verdict_lenient {decaps H sk ct K} (right : decaps H sk ct = some K) (K' : SharedKey) :
    verdict H (lenient decaps H sk) (some (ct, K')) = K' 0 + K 0 + 1 := by
  have read : (ofBits ((flagged (some (ct, K'))).drop 1) : Ciphertext) = ct :=
    congrArg (·.2.1) (ofBits_tape ((1 : F2), ct, K'))
  have key {α : Type} [Format α] [LawfulFormat α] (a : α) (K : SharedKey) : tape (a, K) (bitLength α) = K 0 := by
    rw [tape_prod, ite_eq_right (lt_irrefl _), Nat.sub_self]; exact tape_str_val K 0
  rw [verdict, read, answer, dite_eq_left Nat.one_pos, ite_eq_right (by simp [flip_ne]), lenient, flip_flip, right, Option.some_or]
  simp only [flagged]
  rw [tape_prod, ite_eq_right (by simp), bitLength_F2, Nat.add_sub_cancel_left, key]
  exact congrArg (K' 0 + · + 1) (key 1 K)

theorem pr_flipper (decaps) (oracle : Law Hash) (real : Bool) : (oracle.bind (game decaps flipper 1 real)).pr (· = 1) =
    oracle.ex fun H => (unif SecretKey).ex fun sk => (unif (Str 512)).ex fun z => (unif SharedKey).pr fun random =>
      verdict H (decaps H sk) ((encaps H (publicKey H sk) z).map fun r => (r.1, if real then r.2 else random)) = 1 := by
  have single {α : Type} [Finite α] [Nonempty α] (φ : (Fin 1 → α) → ℝ) : (unif _).ex φ = (unif α).ex fun a => φ fun _ => a :=
    (ex_unif_equiv (Equiv.funUnique (Fin 1) α).symm φ).symm
  simp only [game, Law.pr_bind, single]
  rfl

/-- A program of cost 2^26 wins the game against the lenient Decaps, with one challenge and one query. -/
theorem lenient_loses {decaps} (valid : IsDecaps decaps) : ∃ A : Attacker 1, A.Within (2 ^ 26) 1 1 ∧
    ∃ B₀, ∀ B ≥ B₀, 0.49 ≤ advantage (lenient decaps) A 1 (randomOracle B) := by
  refine ⟨flipper, ?_, (correctness decaps valid).imp fun B₀ error B large => le_trans ?_ (le_abs_self _)⟩
  · obtain ⟨⟨M, program, T, cost, runs⟩, _, _⟩ := flipper_within
    exact ⟨⟨M, program, T, cost.trans (by rw [sizes.2]; norm_num), runs⟩, ‹_›, ‹_›⟩
  have tiny := (error B large).trans_le
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-117.7 : ℝ) ≤ -(10 : ℕ) by norm_num))
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast] at tiny
  have real : 1 ≤ ((randomOracle B).bind (game (lenient decaps) flipper 1 true)).pr (· = 1) +
      exchangeError decaps (randomOracle B) := by
    simp only [pr_flipper, exchangeError, ← Law.ex_add]
    refine Law.const_le_ex _ fun H => Law.const_le_ex _ fun sk => ?_
    rw [Law.pr_not, ← sub_le_iff_le_add, sub_sub_cancel]
    refine Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun z ⟨ct, K, sent, right⟩ => (Law.pr_eq_one _ fun _ => ?_).ge
    rw [sent, Option.map_some, ite_eq_left trivial, verdict_lenient right, CharTwo.add_self_eq_zero, zero_add]
  have random : ((randomOracle B).bind (game (lenient decaps) flipper 1 false)).pr (· = 1) ≤
      1 / 2 + exchangeError decaps (randomOracle B) := by
    rw [← sub_le_iff_le_add]
    simp only [pr_flipper, exchangeError, ← Law.ex_sub, Law.pr.eq_1 (unif (Str 512)), Bool.false_eq_true, ite_false]
    refine Law.ex_le_const _ fun H => Law.ex_le_const _ fun sk => Law.ex_le_const _ fun z => ?_
    by_cases good : ∃ ct K, encaps H (publicKey H sk) z = some (ct, K) ∧ decaps H sk ct = some K
    · obtain ⟨ct, K, sent, right⟩ := id good
      rw [ite_eq_right (not_not.2 good), sub_zero]
      simp only [sent, Option.map_some, verdict_lenient right]
      refine (Law.pr_mono _ fun K' h => ?_).trans
        ((pr_eq_of_unif (law_apply (K := fun _ : Fin 256 => F2) 0) (K 0)).le.trans (by simp))
      revert h; generalize K' 0 = a, K 0 = b; revert a b; decide
    · rw [ite_eq_left good]
      exact (sub_nonpos.2 (Law.pr_le_one _ _)).trans (by norm_num)
  linarith

end ConstantNoise.Examples
