import VariableDensity.Reduction.Tables.RightGuesses
import VariableDensity.Reduction.Tables.WrongGuesses

/-!
# A program with good locks gives hard LPN (Section 4.7)

If the locks are made from samples for a key `k`, then the rows look like samples of LPN. If they are made from uniform
pairs, then the rows look uniform. The two kinds of locks cannot be told apart, so the samples of LPN look uniform.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset

/-- In a chain of hybrids, the advantages add up. -/
scoped instance {X : Type} [Bits X] {S : ℕ} {ε δ : ℝ} : Trans (Indist (X := X) S ε) (Indist S δ) (Indist S (ε + δ)) :=
  ⟨Indist.trans⟩

/-- LPN on the positions `E` is hard for some distribution of secrets of weight `u`. -/
def SomeSecretIsHard (E : Type) [Fintype E] (u : ℕ) (χ : Law F2) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ secrets : Law {T : Finset E // #T = u}, LooksRandom secrets (fun T (a : E → F2) => ∑ i ∈ T.1, a i) χ S ε

namespace Program
variable {Time State Block Guess Locks K : Type} [Bits Locks] {w l u S S' : ℕ} {ε δ : ℝ} {χ : Law F2}
  (P : Program Time State Block Guess Locks w l)

/-- What the rows need from the locks. The unknown key `k` is drawn from `keys`, its right guesses are `r k`, and `lock k κ`
is the law of the locks that are made from samples for `k`. -/
structure GoodLocks (keys : Law K) (r : K → Block → Guess) (lock : K → Keys Time Guess w l → Law Locks) (u S : ℕ) (ε δ : ℝ) :
    Prop where
  /-- Without `k`, the locks look like locks that contain nothing. -/
  look_empty : ∃ empty : Law Locks, ∀ κ, (keys.bind fun k => lock k κ) ≈[S, ε] empty
  /-- Even given `k`, they depend only on the keys of the right guesses. -/
  secrecy : ∀ k κ κ', (∀ t y α, y = r k (P.block t) → κ (t, y, α) = κ' (t, y, α)) → lock k κ = lock k κ'
  /-- Except with probability `δ`, the program opens them, so that the true paths close up. -/
  opening : ∀ k κ, ((lock k κ).pr fun locks => ¬∃ secret, #secret = u ∧ P.ClosesUp κ locks (r k) secret) ≤ δ

variable [Fintype Time] [Fintype State] [Fintype Guess] {P} {keys : Law K} {r : K → Block → Guess}
  {lock : K → Keys Time Guess w l → Law Locks}

/-- **The hybrid argument.** -/
theorem GoodLocks.someSecretIsHard (good : P.GoodLocks keys r lock u S' ε δ)
    (masks : LooksRandom (unif (Strings w l)) F χ S ε) (fits : u ≤ Fintype.card (Node Time State l × Guess))
    (size : S' + S' * (Fintype.card (Node Time State l × Guess) * entryCost w l) ≤ S) :
    SomeSecretIsHard (Node Time State l × Guess) u (noiseSum χ u) S'
      ((2 * Fintype.card (Time × Guess × Str l) + 1) * ε + δ) := by
  -- The secret consists of the entries of the true paths. If they do not close up, any `u` entries will do.
  have exists_secret (k κ locks) : ∃ T : {T : Finset (Node Time State l × Guess) // #T = u},
      (∃ secret, #secret = u ∧ P.ClosesUp κ locks (r k) secret) →
        sample (fun a => ∑ i ∈ T.1, a i) (noiseSum χ u) = P.row (P.keeping (fun B y => y = r k B) χ) κ locks := by
    by_cases closes : ∃ secret, #secret = u ∧ P.ClosesUp κ locks (r k) secret
    · obtain ⟨secret, rfl, closes⟩ := closes
      refine ⟨⟨secret.map ⟨fun v => (v, r k (P.block v.time)), fun _ _ => congrArg Prod.fst⟩, card_map _⟩, fun _ => ?_⟩
      simp only [closes.row_keeping_right, sum_map]
      rfl
    · obtain ⟨T, -, weight⟩ := exists_subset_card_eq (s := univ) fits
      exact ⟨⟨T, weight⟩, closes.elim⟩
  choose T lpn using exists_secret
  obtain ⟨empty, look_empty⟩ := good.look_empty
  refine ⟨keys.bind fun k => (unif _).bind fun κ => (lock k κ).map (T k κ), fun ι _ few => ?_⟩
  replace size := (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) S').trans size
  let n : ℝ := Fintype.card (Time × Guess × Str l)
  refine Indist.mono (ε := δ + n * ε + ε + n * ε) ?_ le_rfl (le_of_eq (by ring))
  calc (keys.bind fun k => (unif _).bind fun κ => (lock k κ).bind fun locks =>
          (sample (fun a => ∑ i ∈ (T k κ locks).1, a i) (noiseSum χ u)).iid ι)
      -- Samples of LPN are rows in which the tables of the wrong guesses have been overwritten.
    _ ≈[S', δ] (keys.bind fun k => P.rows ι (lock k) (P.keeping (fun B y => y = r k B) χ)) :=
      .bind _ fun k => .bind _ fun κ => Close.indist <|
        (Close.of_bad _ fun locks closes => by rw [lpn k κ locks (not_not.1 closes)]).mono (good.opening k κ)
      -- Those tables can be put back, since their locks reveal nothing.
    _ ≈[S', n * ε] (keys.bind fun k => P.rows ι (lock k) fun _ => χ) :=
      .bind _ fun k => (P.rows_indist_keeping masks _ (good.secrecy k) size).symm
      -- This is the output of the reduction. Now give it uniform pairs in place of samples.
    _ = P.rows ι (fun κ => keys.bind fun k => lock k κ) fun _ => χ := keys.bind_comm _ _
    _ ≈[S', ε] (P.rows ι (fun _ => empty) fun _ => χ) := P.rows_indist_of_locks look_empty _
      -- Then every guess behaves like a wrong one.
    _ ≈[S', n * ε] P.rows ι (fun _ => empty) (P.keeping (fun _ _ => False) χ) :=
      P.rows_indist_keeping masks _ (fun _ _ _ => rfl) size
    _ = (unif _).iid ι := by simp only [rows, row_keeping_none, Law.bind_const]

end Program
end VariableDensity
