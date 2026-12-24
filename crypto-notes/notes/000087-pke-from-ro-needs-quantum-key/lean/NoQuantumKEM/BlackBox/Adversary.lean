import NoQuantumKEM.BlackBox.Padding
import NoQuantumKEM.BlackBox.Switching
import NoQuantumKEM.Encryption.Adversary
import Shared.LinearAlgebra.Growth

/-!
# The attack when the oracle is a random permutation

The adversary reads `F` on all short strings, and regards these values as part of the scheme. On the longer strings it
treats `F` as a random function, which it cannot tell from a random permutation, and runs the attack of Theorem 1.1.
-/

noncomputable section
namespace NoQuantumKEM
open Finset Function Shared Shared.Quantum
open Cryptography (QueryAlg)

variable {L s q : ℕ}

/-! ## A random function on the long strings -/

/-- The number of queries in the attack of Theorem 1.1, with `δ = 1 / 50`, on a scheme of size `s`. -/
def attackCost (s : ℕ) : ℕ := exists_adversary.choose * (2 * s + 50) ^ exists_adversary.choose

/-- The attack also works if the scheme's oracle is made from a random oracle with one query. -/
theorem exists_adversary_of_simulation {X Y : Register} [AddCommGroup Y] {Q : Type} [Fintype Q] [DecidableEq Q]
    {E : Encryption Q} {O : (X → Y) → Op Q} (size : E.SizeAtMost s) (simulates : QueryImplements standardOracle O 1)
    (short : Fintype.card (X × Y) ≤ Fintype.card Q ^ 2) :
    ∃ A : (X → Y) → Op E.Challenge → Op Bool, Costs A (attackCost s) ∧
      (unif (X → Y)).ex (fun H => E.correctness (O H) - E.guessProb (O H) (A H)) ≤ 1 / 50 := by
  have simulate {In Out : Type} [Fintype In] [DecidableEq In] [Nonempty In] [Fintype Out] (A : QueryChannel Q In Out) :
      ∃ B : QueryChannel (X × Y) In Out, B.queries ≤ A.queries ∧ ∀ H ρ, B.run (standardOracle H) ρ = A.run (O H) ρ :=
    ((A.hasQueryChannel O).substitute simulates).mono (one_mul _).le
  choose gen gen_queries gen_run using simulate E.gen
  choose enc enc_queries enc_run using fun pk m => simulate (E.enc pk m)
  choose dec dec_queries dec_run using fun pk => simulate (E.dec pk)
  have twice : s ≤ 2 * s := by omega
  have power : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right two_pos twice
  obtain ⟨A, costs, wins⟩ := exists_adversary.choose_spec X Y ⟨E.PublicKey, E.SecretKey, E.Ciphertext, gen, enc, dec⟩
    (2 * s) 50
    { gen := gen_queries.trans (size.gen.trans twice)
      enc := fun pk m => (enc_queries pk m).trans ((size.enc pk m).trans twice)
      dec := fun pk => (dec_queries pk).trans ((size.dec pk).trans twice)
      lengths := size.lengths.imp (fun keys => ⟨keys.1.trans power, keys.2.trans power⟩) fun query =>
        short.trans ((Nat.pow_le_pow_left query 2).trans_eq (by rw [← pow_mul, mul_comm])) } (by norm_num)
  refine ⟨A, costs, ?_⟩
  rw [Law.ex_sub, sub_le_comm]
  simpa only [Encryption.correctness, Encryption.guessProb, Encryption.challenge, stateWith, probOf, QueryChannel.prob,
    gen_run, enc_run, dec_run, Nat.cast_ofNat] using wins

/-- How much less often the adversary guesses the plaintext than it is decrypted. -/
def Encryption.shortfall (E : Encryption (QueryUpTo L)) (A : QueryChannel (QueryUpTo L) E.Challenge Bool)
    (O : Op (QueryUpTo L)) : ℝ :=
  E.correctness O - E.guessProb O (A.run O)

variable {E : Encryption (QueryUpTo L)}

theorem exists_adversary_for_long_functions (size : E.SizeAtMost s) (a : ℕ) (F₀ : LengthPreserving) :
    ∃ A, (redrawLengths uniformFunction a (L + 1) F₀).ex (fun F => E.shortfall A (oracleOf F)) ≤ 1 / 50 ∧
      A.queries ≤ attackCost s := by
  obtain ⟨B, costs, wins⟩ := exists_adversary_of_simulation size (implements_ofOracle a F₀) (card_strings_le L)
  obtain ⟨pad, best⟩ := exists_padding a F₀ fun F H => E.correctness (oracleOf F) - E.guessProb (oracleOf F) (B H)
  obtain ⟨A, queries, run⟩ := costs.exists_unpadded pad
  exact ⟨A, by simpa only [Encryption.shortfall, run] using best.trans wins, queries⟩

/-! ## A random permutation on the long strings -/

/-- A string is long if it has at least this many bits, which is `3 log q + O(1)` for `q` queries in all. -/
def longLength (s : ℕ) : ℕ := Nat.log 2 (800 * (2 * attackCost s + 6 * s) ^ 3) + 1

theorem exists_adversary_for_long_permutations (size : E.SizeAtMost s) (F₀ : LengthPreserving) :
    ∃ A, (redrawLengths uniformPermutation (longLength s) (L + 1) F₀).ex (fun F => E.shortfall A (oracleOf F)) ≤
      1 / 25 ∧ A.queries ≤ attackCost s := by
  obtain ⟨A, wins, queries⟩ := exists_adversary_for_long_functions size (longLength s) F₀
  have long : 800 * (2 * attackCost s + 6 * s) ^ 3 < 2 ^ longLength s := Nat.lt_pow_succ_log_self one_lt_two _
  generalize hd : 2 * attackCost s + 6 * s = d at long
  have small : (8 * d ^ 3 / 2 ^ longLength s : ℝ) ≤ 1 / 100 := by
    have long : (800 * d ^ 3 : ℝ) < 2 ^ longLength s := by exact_mod_cast long
    rw [div_le_iff₀ (by positivity)]
    linarith
  have decrypts := (size.correctness_ofDegree.mono (e := d) (by omega)).switch_long_lengths (longLength s) (L + 1) F₀
  have guesses :=
    ((size.guessProb_ofDegree queries).mono (e := d) (by omega)).switch_long_lengths (longLength s) (L + 1) F₀
  refine ⟨A, ?_, queries⟩
  simp only [Encryption.shortfall, Law.ex_sub] at wins ⊢
  linarith [(abs_le.1 decrypts).1, (abs_le.1 guesses).2]

/-! ## Reading the short strings -/

/-- What `F` does to the strings that are shorter than `a`, among those of at most `L` bits. -/
def shortPart (a L : ℕ) (F : LengthPreserving) : LengthPreserving := fun ℓ => if ℓ < a ∧ ℓ < L + 1 then F ℓ else id

/-- A function of a few values of the oracle can be computed by reading them. -/
private theorem exists_queryAlg {X Y : Register} {α : Type} (S : Finset X) (f : (X → Y) → α)
    (depends : DependsOn f S) : ∃ T : QueryAlg X Y α, T.AtMost S.card ∧ ∀ H, T.run H = f H := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨.ret (f Classical.ofNonempty), trivial, fun H => depends (by simp)⟩
  | insert x S new ih =>
    choose T depth run using fun y => ih (fun H => f (update H x y)) fun H H' same => depends fun z hz => by
      obtain rfl | ne := eq_or_ne z x
      exacts [by simp, by simpa [ne] using same z (by simpa [ne] using hz)]
    exact ⟨.ask x T, by rw [card_insert_of_notMem new]; exact depth, fun H => by simp [QueryAlg.run, run]⟩

theorem exists_after_reading_short {In Out : Type} [Fintype In] [DecidableEq In] [Nonempty In] [Fintype Out] (a : ℕ)
    {A : LengthPreserving → QueryChannel (QueryUpTo L) In Out} (queries : ∀ F₀, (A F₀).queries ≤ q) :
    ∃ B : QueryChannel (QueryUpTo L) In Out, B.queries ≤ a * 2 ^ a + q ∧
      ∀ F, B.run (oracleOf F) = (A (shortPart a L F)).run (oracleOf F) := by
  let whole (H : StringsUpTo L → Strings L) := ofOracle 0 (fun _ => id) H
  let short : Finset (StringsUpTo L) := univ.filter (·.1.1 < a)
  have few : short.card ≤ a * 2 ^ a := by
    refine (card_le_card_of_injOn (t := range a ×ˢ (univ : Finset (BitString a))) (fun x => (x.1.1, resize a x.2))
      (fun x hx => by simpa [short] using hx) ?_).trans_eq (by simp)
    rintro ⟨ℓ, x⟩ hx ⟨ℓ', x'⟩ - same
    obtain rfl : ℓ = ℓ' := Fin.ext (congrArg Prod.fst same)
    have below : ℓ.1 < a := by simpa [short] using hx
    exact congrArg (Sigma.mk ℓ) <| funext fun i => by
      simpa [resize] using congrFun (congrArg Prod.snd same) ⟨i, i.2.trans below⟩
  obtain ⟨T, depth, reads⟩ := exists_queryAlg short (fun H => shortPart a L (whole H)) fun H H' same =>
    funext fun ℓ => by
      by_cases below : ℓ < a ∧ ℓ < L + 1
      · simp only [shortPart, ite_eq_left below, whole, ofOracle, onLengths, dite_eq_left (And.intro ℓ.zero_le below.2)]
        exact funext fun x => congrArg (resize ℓ) (same ⟨⟨ℓ, below.2⟩, x⟩ (by simpa [short] using below.1))
      · simp only [shortPart, ite_eq_right below]
  obtain ⟨B, total, run⟩ := (Costs.afterReading depth fun F₀ => costs_unpadded (queries F₀)).exists_run_eq
  refine ⟨B, by omega, fun F => ?_⟩
  have part : shortPart a L (whole (padded L F)) = shortPart a L F := funext fun ℓ => by
    unfold shortPart
    split_ifs with below
    exacts [ofOracle_padded _ F ℓ below.2, rfl]
  rw [run, reads, part, unpadded_padded]

/-! ## The whole attack -/

/-- Against a random permutation, an adversary with polynomially many queries guesses the plaintext nearly as often as
it is decrypted. -/
theorem exists_adversary_for_permutations : ∃ q, PolyBounded q ∧ ∀ (L : ℕ) (E : Encryption (QueryUpTo L)) (s : ℕ),
    E.SizeAtMost s → ∃ A : QueryChannel (QueryUpTo L) E.Challenge Bool, A.queries ≤ q s ∧
      ∫ F, E.correctness (oracleOf F) ∂randomPermutation - 1 / 25 ≤
        ∫ F, E.guessProb (oracleOf F) (A.run (oracleOf F)) ∂randomPermutation := by
  have cost : PolyBounded attackCost := by unfold attackCost; fun_prop
  have strings : PolyBounded fun s => 2 ^ longLength s :=
    PolyBounded.mono (g := fun s => (800 * (2 * attackCost s + 6 * s) ^ 3 + 1) * 2) (by fun_prop) fun s =>
      Nat.mul_le_mul_right 2 (Nat.pow_log_le_add_one 2 _)
  refine ⟨fun s => longLength s * 2 ^ longLength s + attackCost s,
    ((strings.mono fun _ => Nat.lt_two_pow_self.le).mul strings).add cost, fun L E s size => ?_⟩
  choose A wins queries using exists_adversary_for_long_permutations size
  obtain ⟨B, total, run⟩ := exists_after_reading_short (longLength s) queries
  have decrypts := size.correctness_ofDegree.integrable
  have guesses := (size.guessProb_ofDegree total).integrable
  refine ⟨B, total, ?_⟩
  -- We condition on the short strings.
  rw [sub_le_comm, ← MeasureTheory.integral_sub decrypts guesses]
  refine integral_le_of_redrawLengths (decrypts.sub' guesses) (longLength s) (L + 1) fun F =>
    le_of_eq_of_le ?_ (wins (shortPart (longLength s) L F))
  refine Law.ex_congr (Law.pi fun ℓ : Fin (L + 1) => uniformPermutation ℓ) fun g => ?_
  have part : shortPart (longLength s) L (onLengths (longLength s) F g) = shortPart (longLength s) L F :=
    funext fun ℓ => by simp only [shortPart, onLengths]; split_ifs <;> first | rfl | omega
  have oracle : oracleOf (onLengths (longLength s) (shortPart (longLength s) L F) g) (L := L) =
      oracleOf (onLengths (longLength s) F g) :=
    oracleOf_congr fun ℓ below => by simp only [shortPart, onLengths]; split_ifs <;> first | rfl | omega
  simp only [Law.ex_pure, Encryption.shortfall, run, part, oracle]

end NoQuantumKEM
