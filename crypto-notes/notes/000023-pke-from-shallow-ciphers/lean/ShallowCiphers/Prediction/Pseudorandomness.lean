import ShallowCiphers.Prediction.ChosenPlaintexts
import ShallowCiphers.Statements

/-! # A pseudorandom cipher is hard to predict (Lemma 8.2)

A random permutation cannot be predicted outside the chosen plaintexts. So comparing a prediction with the true
ciphertext tells a predictable cipher from a random permutation. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {l n : ℕ}

/-- Given its values on X, a random permutation is equally likely to take each of the remaining values at x. -/
theorem randomPermutation_unpredictable {X : Finset (Str n)} {guess : (Str n → Str n) → Str n} {x : Str n} (fresh : x ∉ X)
    (reads : ∀ f g, (∀ y ∈ X, f y = g y) → guess f = guess g) :
    Xᶜ.card * (randomPermutation n).pr (fun f => guess f = f x) ≤ 1 := by
  let preimage : Law (Str n) := law fun π : Equiv.Perm (Str n) => π.symm (guess π)
  have equal (y : Str n) (mem : y ∈ Xᶜ) : preimage.pr (· = y) = (randomPermutation n).pr fun f => guess f = f x := by
    let swap (π : Equiv.Perm (Str n)) : Equiv.Perm (Str n) := (Equiv.swap x y).trans π
    have involution : Function.Involutive swap := fun π => Equiv.ext fun z => by simp [swap]
    have unseen (π : Equiv.Perm (Str n)) : guess (swap π) = guess π := reads _ _ fun z read => congrArg π <|
      Equiv.swap_apply_of_ne_of_ne (fun e => fresh (e ▸ read)) fun e => Finset.mem_compl.1 mem (e ▸ read)
    rw [randomPermutation, ← law_comp (law_bijective involution.bijective) fun π : Equiv.Perm (Str n) => ⇑π]
    refine (unif (Equiv.Perm (Str n))).pr_congr fun π => ?_
    change π.symm (guess π) = y ↔ guess (swap π) = π (Equiv.swap x y x)
    rw [unseen, Equiv.swap_apply_left, Equiv.symm_apply_eq]
  calc _ = ∑ y ∈ Xᶜ, preimage.pr (· = y) := by rw [Finset.sum_congr rfl equal, Finset.sum_const, nsmul_eq_mul]
    _ = preimage.pr (· ∈ Xᶜ) := (preimage.pr_mem _).symm
    _ ≤ 1 := preimage.pr_le_one _

theorem not_predicted_of_pseudorandom {E : Str l → Str n → Str n} {keys : Law (Str l)} {Z : ℕ}
    (small : 100 * (2 * Z + n + 1) ≤ 2 ^ n) (random : keys.map E ≈[Z + 2 * n, 9 / 10] randomPermutation n) :
    ¬PredictedInSize E Z := by
  rintro ⟨A, size, predicts⟩
  obtain ⟨X, few, reads⟩ := exists_chosen_plaintexts size
  have many : (100 : ℝ) ≤ Xᶜ.card := by
    have total : X.card + Xᶜ.card = 2 ^ n := by simpa using X.card_add_card_compl
    exact_mod_cast (by omega : 100 ≤ Xᶜ.card)
  have rare : (unif (Str n)).pr (· ∈ X) ≤ 1 / 100 := by
    rw [pr_unif_mem, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul]
    exact_mod_cast (by simp; omega : X.card * 100 ≤ Fintype.card (Str n))
  -- At a plaintext that was not chosen, the prediction is right for at most 91% of the keys.
  have each (x : Str n) : keys.pr (fun k => A (E k, x) = E k x) ≤ 91 / 100 + if x ∈ X then 1 else 0 := by
    split_ifs with fresh
    · linarith [keys.pr_le_one fun k => A (E k, x) = E k x]
    have test := HasCirc.eqTest (size.comp_proj (f := fun f => (f, x)) (by fun_prop))
      ((IsProj.apply (δ := fun _ => Str n) x).hasCirc (s := 0))
    have close := (abs_le.1 (random _ (test.mono (by simp)))).2
    have ideal := randomPermutation_unpredictable (guess := fun f => A (f, x)) fresh fun f g => reads f g x
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_map] at close
    nlinarith [(randomPermutation n).pr_nonneg fun f => A (f, x) = f x]
  have upper := (unif (Str n)).ex_mono each
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq] at upper
  have lower := (keys.const_le_ex predicts).trans_eq (Law.ex_comm ..)
  linarith [lower.trans upper]

theorem pseudorandom_ciphers_are_hard_to_predict : Statements.PseudorandomCiphersAreHardToPredict := by
  intro E s s_lt random
  obtain ⟨s', above, below⟩ := exists_between (max_lt s_lt one_pos)
  obtain ⟨s_lt', s'_pos⟩ := max_lt_iff.1 above
  have small : ∀ᶠ n in atTop, 100 * (2 * expSize s' n + n + 1) ≤ 2 ^ n := by growth
  filter_upwards [random, eventually_ge_atTop 1, small] with n random pos small allowed
  obtain ⟨keys, random⟩ := random allowed
  exact not_predicted_of_pseudorandom (by linarith [expSize_mono pos s_lt'.le]) random

/-- Security in the usual sense implies the assumption, at every smaller exponent. -/
theorem CipherFamily.Pseudorandom.hardToPredict {E : CipherFamily} {s s' : ℝ} (random : E.Pseudorandom s)
    (pos : 0 < s') (lt : s' < s) (lt_one : s' < 1) : E.HardToPredict s' := by
  refine pseudorandom_ciphers_are_hard_to_predict E s' lt_one ?_
  have fits : ∀ᶠ n in atTop, expSize s' n + 2 * n ≤ expSize s n := by growth
  filter_upwards [random, fits] with n random fits allowed
  exact (random allowed).imp fun keys close => close.mono fits (by norm_num)

end ShallowCiphers
