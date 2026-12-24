import EarlyWarning.Statements.Exchange
import EarlyWarning.Sanity.Queries

/-!
# An eavesdropper who tries every secret wins

She hashes every secret with the messages of every attempt, and accepts if one of the results is the key that she is shown. The
sender's key is among these results. There are fewer than `2 ^ 160` of them, so a uniform key of 256 bits almost never is.
-/

noncomputable section
namespace EarlyWarning

namespace BruteForce

/-- The part of a view that does not depend on which key is shown. -/
abbrev Messages := Fin 100 → PublicKey × Ciphertext × Bool

section
variable {ι : Type} {query : ι → Messages → HashInput}

open Classical in
/-- Make the queries `query i` to `F`, and accept if one of them gives the key that is shown. -/
def tryAll (query : ι → Messages → HashInput) (O : Hashes) (x : View) : Law Bool := .pure (∃ i, x.2 = (O.F (query i x.1)).2)

theorem ex_tryAll (O : Hashes) (messages : Messages) (key : Key → Key) :
    ((unif Key).ex fun other => (tryAll query O (messages, key other)).pr (· = true)) =
      (unif Key).pr fun other => ∃ i, key other = (O.F (query i messages)).2 := by
  classical
  simp only [tryAll, Law.pr_pure, decide_eq_true_eq, Law.pr_eq (unif Key)]

theorem runs_tryAll [Finite ι] (wiring : ∀ i, IsWiring (query i)) (few : (Nat.card ι : ℝ) ≤ 2 ^ 160) :
    RunsWithHashes ∅ (tryAll query) (2 ^ 190) := by
  have := Fintype.ofFinite ι
  have input : IsWiring fun x : View × Tag × Key => x := .id
  have compare := (input.fst.snd.computes.decideEq input.snd.snd.computes).mono (T' := 72) (by norm_num)
  have results := UsesHashes.pi fun i => (UsesHashes.F.comp ((wiring i).comp (IsWiring.id (α := View)).fst).computes).map compare
  have any := (Computes.table not).comp
    ((IsWiring.id (α := View × (ι → Bool))).snd.computes.decideEq (IsWiring.const fun _ => false).computes)
  refine ((results.map any).congr fun O x => ?_).runsWithHashes ?_
  · rw [Law.map_pure, tryAll]
    refine congrArg Law.pure (Bool.eq_iff_iff.2 ?_)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, funext_iff (g := fun _ : ι => false), not_forall, not_not]
  · rw [Nat.card_eq_fintype_card] at few
    simp only [size_fun, size_bool, Fintype.card_bool, mul_one]
    push_cast
    linarith

theorem pr_string_eq {a b : ℕ} [NeZero b] (y : Fin a → Fin b) : (unif (Fin a → Fin b)).pr (· = y) = 1 / (b : ℝ) ^ a := by
  simp [pr_unif_eq]

/-- A uniform key is unlikely to be one of `2 ^ 160` given ones. -/
theorem pr_key_mem_le [Finite ι] (few : (Nat.card ι : ℝ) ≤ 2 ^ 160) (keys : ι → Key) :
    ((unif Key).pr fun other => ∃ i, other = keys i) ≤ 0.001 := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at few
  exact (Law.pr_exists_le_card_mul_const _ fun i => (pr_string_eq (keys i)).le).trans
    ((mul_le_mul_of_nonneg_right few (by positivity)).trans (by norm_num))

end

/-- The input of `F` in the attempt `guess.1`, if its secret is `guess.2`. -/
def guessedInput (guess : Fin 100 × Secret) (messages : Messages) : HashInput :=
  ((messages guess.1).1, (messages guess.1).2.1.1, guess.2)

theorem isWiring_guessedInput (guess : Fin 100 × Secret) : IsWiring (guessedInput guess) :=
  have attempt := (IsWiring.id (α := Messages)).eval guess.1
  attempt.fst.prodMk (attempt.snd.fst.fst.prodMk (.const guess.2))

theorem card_guesses_le : (Nat.card (Fin 100 × Secret) : ℝ) ≤ 2 ^ 160 := by
  have card (a b m : ℕ) [NeZero m] : (Nat.card (Fin a × (Fin b → ZMod m)) : ℝ) = a * (m : ℝ) ^ b := by simp
  rw [card, M_eq, K_eq]
  norm_num

theorem senderKey_eq {O : Hashes} {a : Attempt} (h : a ∈ (attempt O).support) : a.senderKey = (O.F (a.pk, a.ct.1, a.secret)).2 := by
  simp only [attempt, Law.bind_eq, Law.mem_support_bind, Law.pure_eq, Law.support_pure, Finset.mem_singleton] at h
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
  rfl

/-- A run consists of at most `m` possible attempts. -/
theorem of_mem_support_attempts {O : Hashes} {m : ℕ} {run : List Attempt} (h : run ∈ (attempts O m).support) :
    run.length ≤ m ∧ ∀ a ∈ run, a ∈ (attempt O).support := by
  induction m generalizing run with
  | zero => simp_all [attempts]
  | succ m ih =>
    rw [attempts, Law.bind_eq, Law.mem_support_bind] at h
    obtain ⟨a, possible, h⟩ := h
    split_ifs at h
    · obtain rfl : run = [a] := by simpa using h
      simpa using possible
    · obtain ⟨rest, later, rfl⟩ := (Law.mem_support_map (f := (a :: ·))).1 h
      simpa [possible] using ih later

/-- The probability that `A` accepts a given run, when she is shown the sender's key, or else a uniform one. -/
def accepts (A : Hashes → View → Law Bool) (real : Bool) (O : Hashes) (run : List Attempt) : ℝ :=
  (unif Key).ex fun other => (A O (view run fun a => if real then a.senderKey else other)).pr (· = true)

/-- On a run with a successful attempt, the guesses almost always tell the two keys apart. -/
theorem le_accepts_sub {O : Hashes} {run : List Attempt} (h : run ∈ (exchange O).support) (success : ∃ a ∈ run, a.succeeded) :
    0.999 ≤ accepts (tryAll guessedInput) true O run - accepts (tryAll guessedInput) false O run := by
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 success)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some found)
  rw [exchange] at h
  obtain ⟨short, possible⟩ := of_mem_support_attempts h
  simp only [accepts, view, found, Option.elim_some, ex_tryAll]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  refine le_trans (by norm_num)
    (sub_le_sub (Law.pr_eq_one _ fun _ => ⟨(⟨i, hi.trans_le short⟩, run[i].secret), ?_⟩).ge (pr_key_mem_le card_guesses_le _))
  rw [senderKey_eq (possible _ (List.getElem_mem hi)), guessedInput, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

/-- Almost every run has a successful attempt, so the other runs make little difference to an advantage. -/
theorem le_advantage (agree : PartiesAgree) {A : Hashes → View → Law Bool}
    (gap : ∀ O, ∀ run ∈ (exchange O).support, (∃ a ∈ run, a.succeeded) → 0.999 ≤ accepts A true O run - accepts A false O run) :
    0.99 ≤ advantage A := by
  classical
  let fails (run : List Attempt) := ¬∃ a ∈ run, a.recipientKey = some a.senderKey
  have always (O) (run) (h : run ∈ (exchange O).support) :
      0.999 - 2 * (if fails run then 1 else 0) ≤ accepts A true O run - accepts A false O run := by
    split_ifs with failure
    · have : 0 ≤ accepts A true O run := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
      have : accepts A false O run ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _
      linarith
    · obtain ⟨a, ha, key⟩ := not_not.1 failure
      linarith [gap O run h ⟨a, ha, by simp [Attempt.succeeded, key]⟩]
  have rare : ((unif Hashes).bind exchange).pr fails ≤ 1 / 2 ^ 10 :=
    agree.1.le.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
  have total (real) : ((unif Hashes).ex fun O => (exchange O).ex (accepts A real O)) = (eavesdrop A real).pr (· = true) := by
    simp only [eavesdrop, Law.bind_eq, Law.pr_bind]
    rfl
  have mean := Law.ex_mono (unif Hashes) fun O => Law.ex_mono_support (exchange O) (always O)
  simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul, total] at mean
  rw [Law.pr_eq, Law.ex_bind] at rare
  exact le_trans (by linarith) (le_abs_self _)

end BruteForce

open BruteForce

/-- The eavesdropper who tries every secret for every attempt. -/
def tryEverySecret : Hashes → View → Law Bool := tryAll guessedInput

theorem runs_tryEverySecret : RunsWithHashes ∅ tryEverySecret (2 ^ 190) := runs_tryAll isWiring_guessedInput card_guesses_le

theorem advantage_tryEverySecret (agree : PartiesAgree) : 0.99 ≤ advantage tryEverySecret :=
  le_advantage agree fun _ _ => le_accepts_sub

end EarlyWarning
