import ManyRounds.Cipher.KnownPairs
import ManyRounds.Hint.Choices
import ManyRounds.Hint.Distinguisher
import ManyRounds.Hint.Generator
import ManyRounds.Hint.LongLabels
import ManyRounds.Hint.Loop
import ManyRounds.Hint.OneString
import ManyRounds.Hint.Receiver
import ManyRounds.Statements

/-! # The second ingredient: circular security (Sections 3 and 9)

From known plaintexts we build an instance of the hint problem whose secret is a small part of the key. A ciphertext is a
string that the holder of this secret can compute if the encryption stays on entries that she knows, and can't predict
if it strays to a fresh one.

The construction is in four files of definitions, best read in this order.

* `Hint.Plaintexts`: the plaintexts that are retained from round to round, and those that are covered.
* `Hint.Questions`: does this input select a listed line?
* `Hint.Selection`: masks, companions, references and probes, and what it means to be fresh.
* `Hint.Views`: who knows what. The result is a `Dialogue`, a notion that does not mention the cipher.

The proof then has four steps.

1. `exists_dialogue`: the plaintexts exist (`Hint.Plenty`, `Hint.Served`), the masks of an answer no are fresh
   (`Hint.Fresh`), and fresh masks are uniform (`Hint.Hiding`).
2. `dialogue_is_efficient`: the answers determine the S-boxes, and so the masks of an answer yes (`Hint.Receiver`).
3. `closing_the_loop`: garbled circuits turn any such dialogue into an instance of the hint problem (`Hint.Loop`).
4. `secret_is_hard_to_find`: whoever solves the instance breaks the cipher (`Hint.Distinguisher`). -/

noncomputable section
namespace ManyRounds
open Pke Finset Filter Classical

variable {R D : ℕ}

/-- **A hard planted distribution.** If the cipher is secure, then some random instance of the hint problem, of size
polynomial in N, hides its secret from circuits of size 2^K. -/
theorem hard_planted_distribution (stage : 0 < R) (wide : 300 * (R + 1) ≤ D) : ∃ c, ∀ᶠ u in atTop,
    ∀ (C : Design D u) (K E : ℕ), K + c * u ≤ E → KPA (C.cipher (R + 1)) ((4 ^ u) ^ (5 * D * (R + 1))) (2 ^ E) →
      HasGenerators (seedLength R D u) E → ∃ v ≤ 2 ^ (c * u), ∃ T ≤ 2 ^ (c * u),
        AnyPredicate.Lock v (Fin (seedLength R D u) ⊕ Fin (seedLength R D u)) T (2 ^ K) := by
  obtain ⟨c₁, efficient⟩ := dialogue_is_efficient R D
  obtain ⟨c₂, loop⟩ := closing_the_loop R
  obtain ⟨c₃, hard⟩ := secret_is_hard_to_find D stage
  obtain ⟨c, sizes⟩ := sizes_are_polynomial c₁ c₂ c₃
  refine ⟨c, ?_⟩
  filter_upwards [eventually_large wide, eventually_le_seedLength R D (100 * (c₂ + 1))]
    with u large long C K E level secure generators
  -- The cipher provides a dialogue, and everything in it has size at most T.
  obtain ⟨L, P, good, hides⟩ := exists_dialogue large C
  obtain ⟨facts, efficient⟩ := efficient u large C L P
  obtain ⟨T, two, words, circuits, hT, instanceSize, forLoop, forTest⟩ := sizes u K E large.u_pos level
  have seeds : seedLength R D u ≤ T := seedLength_le_words.trans words
  have floor : (1 / T : ℝ) ≤ 18 / seedLength R D u :=
    div_le_div₀ (by norm_num) (by norm_num) (by exact_mod_cast seedLength_pos R D u) (by exact_mod_cast seeds)
  -- Either the instance that the dialogue yields is hard, or its secret can be found.
  rcases loop _ _ _ _ T (2 ^ K) E _ (Lists.dialogue P) two seeds (facts.trans circuits)
    (fun j => (L.card_question large j.2).trans words) (efficient.mono circuits) hides good floor generators forLoop
    with lock | ⟨A, small, finds⟩
  · exact ⟨_, facts.trans (circuits.trans hT), _, instanceSize, lock⟩
  -- The second would break the cipher.
  have fails := hard u large C _ (secure.mono le_rfl forTest).lookUniform L P A small
  have split := finds.trans ((Pke.Law.pr_mono _ fun ω found => (Classical.em (Lists.Good P ω)).imp_left (⟨·, found⟩)).trans
    ((Pke.Law.pr_or_le _ _ _).trans (add_le_add fails good)))
  have error : ((c₂ + 1) * (18 / seedLength R D u) : ℝ) ≤ 1 / 5 := by
    have long : (100 * (c₂ + 1) : ℝ) ≤ seedLength R D u := by exact_mod_cast long
    rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast seedLength_pos R D u)]
    linarith only [long, Nat.cast_nonneg (α := ℝ) c₂]
  exact absurd split (by linarith only [error])

/-- The hint problem is hard, given the cipher at one word length and a generator with short seeds. -/
theorem hint_hard_at (stage : 0 < R) (wide : 300 * (R + 1) ≤ D) : ∃ c, ∀ᶠ u in atTop, ∀ (C : Design D u) (y L : ℕ),
    c * u ≤ y → L + 3 * y ≤ 2 ^ u → KPA (C.cipher (R + 1)) ((4 ^ u) ^ (5 * D * (R + 1))) (2 ^ (23 * (L + y))) →
      HasGenerators (seedLength R D u) (23 * (L + y)) → HintIsHard y L := by
  obtain ⟨c, planted⟩ := hard_planted_distribution stage wide
  obtain ⟨c', labels⟩ := hint_hard_of_lock
  refine ⟨c + c' * (c + 2), ?_⟩
  filter_upwards [planted, eventually_ge_atTop 1] with u planted pos C y L room short secure generators
  rw [show (c + c' * (c + 2)) * u = c * u + c' * (c * u + u + u) by ring] at room
  obtain ⟨v, hv, T, hT, lock⟩ := planted C (7 * L + 22 * y) _ (by omega) secure generators
  have up {a : ℕ} (h : a ≤ c * u + u) : 2 ^ a ≤ 2 ^ (c * u + u) := Nat.pow_le_pow_right two_pos h
  rw [hintIsHard_iff]
  exact labels v _ T (c * u + u) y L _ (hv.trans (up (by omega))) (up ((Nat.div_le_self _ _).trans (by omega)))
    (hT.trans (up (by omega))) (short.trans (up (by omega)))
    (le_trans (Nat.mul_le_mul_left c' (Nat.add_le_add_left pos _)) (by omega)) (by omega) lock generators

/-- **Proposition 8.3.** The generator comes from the same cipher with words that are shorter by a constant factor. -/
theorem hint_problem_is_hard : Statements.HintProblemIsHard := by
  intro r rounds D wide
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  obtain ⟨c, hard⟩ := hint_hard_at (by omega) wide
  obtain ⟨g, generators⟩ := cipher_gives_generators R.succ_pos wide
  obtain ⟨u₀, large⟩ := eventually_atTop.1 (hard.and generators)
  -- The generator has the word length v = y/A, and the dialogue has the word length av.
  obtain ⟨a, a_pos, seeds⟩ := exists_pow_le_seedLength R D g
  obtain ⟨A, hA⟩ : ∃ A, A = (c + 1) * a := ⟨_, rfl⟩
  have A_pos : 0 < A := hA ▸ Nat.mul_pos c.succ_pos a_pos
  refine ⟨2 * A + (g + 1) * 23, by omega, eventually_atTop.2 ⟨(u₀ + 1) * A, fun y y_large L short secure => ?_⟩⟩
  have v_large : u₀ + 1 ≤ y / A := (Nat.le_div_iff_mul_le A_pos).2 y_large
  have below : c * (a * (y / A)) + a * (y / A) ≤ y := le_trans (le_of_eq (by rw [hA]; ring)) (Nat.mul_div_le y A)
  have above : y ≤ (2 * A + (g + 1) * 23) * (y / A) :=
    (lt_two_mul_mul_div (by omega)).le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have level : g * (23 * (L + y)) + 23 * (L + y) ≤ (2 * A + (g + 1) * 23) * (L + y) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.le_add_left ((g + 1) * 23) _))
  replace short := short.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left (by omega) A_pos))
  generalize y / A = v at *
  have longer : v ≤ a * v := Nat.le_mul_of_pos_left v a_pos
  have := Nat.pow_le_pow_right two_pos longer
  obtain ⟨C', small⟩ := secure v above (by omega)
  obtain ⟨C, big⟩ := secure (a * v) (above.trans (Nat.mul_le_mul_left _ longer)) (by omega)
  exact (large (a * v) (by omega)).1 C y L (by omega) (by omega)
    (big.mono le_rfl (Nat.pow_le_pow_right two_pos (by omega)))
    ((large v (by omega)).2 C' _ _ (seeds v) (by omega) (by omega)
      (small.lookUniform.mono le_rfl (Nat.pow_le_pow_right two_pos (by omega))))

end ManyRounds
