import ShallowCiphers.Examples.Hypotheses
import ShallowCiphers.Examples.RandomChoices
import ShallowCiphers.Examples.Rank
import ShallowCiphers.Examples.StandardNotions
import ShallowCiphers.Main
import ShallowCiphers.Oracle
import ShallowCiphers.Oracle.WithoutOracle

/-! # Tests of the definitions

No shallow cipher is known to be hard to predict, but the definitions can be tested from both sides. The
conditions on the shape of a cipher can be met, and so can hardness of prediction once depth is not restricted. Predictors
and solvers are strong enough to break what is obviously weak. The notion of rank is tested in `Examples.Rank`, depth and
pseudorandomness in `Examples.StandardNotions`, the other hypotheses in `Examples.Hypotheses` and
`Examples.RandomChoices`, and the definitions with an oracle in `Oracle.WithoutOracle`. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-! ## The hypotheses can be met -/

/-- Any choice of rounds, c log n of them for each multiple n of the column length, defines a family of networks. So it is
shallow and has short keys. -/
theorem exists_family_of_networks {a w : ℕ} (pos : 0 < a * w) (c : ℕ)
    (rounds : (n : ℕ) → Fin (c * n.log2) → Round (n / (a * w)) a w) :
    ∃ E : CipherFamily, E.lengths = {n | a * w ∣ n} ∧ E.Shallow ∧ E.KeyExponent 1 ∧ ∀ n ∈ E.lengths,
      ∃ (block : Position (n / (a * w)) a w ≃ Fin n) (key : _ ≃ Fin (E.keyLength n)),
        ∀ k x, E.encrypt n k x ∘ block = network (rounds n) (fun i p => k (key (i, p))) (x ∘ block) := by
  let block (n : ℕ) (h : a * w ∣ n) : Position (n / (a * w)) a w ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [mul_assoc, Nat.div_mul_cancel h])
  let key (n : ℕ) := Fintype.equivFin (Fin (c * n.log2 + 1) × Position (n / (a * w)) a w)
  let E : CipherFamily := {
    lengths := {n | a * w ∣ n}
    enough_lengths := (eventually_ge_atTop (a * w)).mono fun y large =>
      ⟨a * w * (y / (a * w) + 1), ⟨_, rfl⟩, (Nat.lt_mul_div_succ y pos).le,
        by linarith [Nat.mul_div_le y (a * w)]⟩
    keyLength n := Fintype.card (Fin (c * n.log2 + 1) × Position (n / (a * w)) a w)
    encrypt n k x := if h : a * w ∣ n then
      network (rounds n) (fun i p => k (key n (i, p))) (x ∘ block n h) ∘ (block n h).symm else x }
  have computes (n : ℕ) (h : a * w ∣ n) (k x) :
      E.encrypt n k x ∘ block n h = network (rounds n) (fun i p => k (key n (i, p))) (x ∘ block n h) := by
    funext p
    simp only [E, dite_eq_left h, Function.comp_apply, Equiv.symm_apply_apply]
  have shape := networks_are_shallow E a w ⟨c, .of_forall fun n h => ⟨_, _, _, _, _, le_rfl, computes n h⟩⟩
  exact ⟨E, rfl, shape.1, shape.2, fun n h => ⟨_, _, computes n h⟩⟩

/-- Some family of permutations with n-bit keys is hard to predict at every exponent below 1. It is the cipher of
Theorem 12.1, with the oracle written into its tables, so we have no bound on its depth. -/
theorem exists_hard_cipher : ∃ E : CipherFamily, (∀ n, E.keyLength n = n) ∧
    (∀ n k, Function.Bijective (E.encrypt n k)) ∧ ∀ s < (1 : ℝ), E.HardToPredict s := by
  obtain ⟨O, ⟨E, keys, bijective, -, hard⟩, -⟩ := fails_relative_to_an_oracle
  exact ⟨E, keys, bijective, fun s lt => (hard s lt).mono fun n hard allowed ⟨A, size, predicts⟩ =>
    hard allowed ⟨A, size.with, predicts⟩⟩

/-! ## Weak ciphers and weak maps are broken -/

/-- Above the exponent 1 a circuit can try all witnesses. -/
theorem witnesses_can_be_tried {σ : ℝ} (one_lt : 1 < σ) : ¬ShortWitnessesAreHard σ := by
  rintro ⟨c, hard⟩
  have fits : ∀ᶠ v : ℕ in atTop, 2 ^ v * v ^ c + 1 ≤ expSize σ v := by growth
  obtain ⟨v, ⟨⟨p, -, Ver, shallow, hard⟩, pos⟩, fits⟩ := ((hard.and (eventually_ne_atTop 0)).and fits).exists
  have none := HasCirc.prod_unary Finset.univ (fun (_ : Str v) b => b + 1) fun k _ =>
    shallow.hasCirc.comp_proj (f := fun y => (y, k)) (by fun_prop)
  refine hard ⟨_, (none.op (· + ·) ((IsProj.const 1).hasCirc (s := 0))).mono (le_trans ?_ fits), fun y => ?_⟩
  · simpa [Nat.sub_add_cancel (Nat.two_pow_pos _)] using two_pow_mul_log2_le pos c
  · simp [Finset.prod_eq_zero_iff, CharTwo.add_eq_zero]

/-- So it can try all assignments. -/
theorem assignments_can_be_tried {σ : ℝ} (one_lt : 1 < σ) : ¬ThreeSatIsHard σ := fun hard =>
  witnesses_can_be_tried one_lt (short_witnesses_of_three_sat hard)

/-- And a predictor can try all keys. -/
theorem keys_can_be_tried {E : CipherFamily} {s : ℝ} (shallow : E.Shallow) (keys : E.KeyExponent 1) (one_lt : 1 < s) :
    ¬E.HardToPredict s := fun hard =>
  witnesses_can_be_tried (σ := (1 + s) / 2) (by linarith) <|
    (cipher_meets_both_hypotheses E s shallow keys (by linarith) hard).2 _ (by linarith) (by linarith)

/-- Adding the key is predicted by n gates, from the ciphertext of 0. -/
theorem one_time_pad_is_predicted (n : ℕ) : PredictedInSize (fun k x : Str n => x + k) n := by
  refine ⟨fun p => p.2 + p.1 0, ?_, fun k => ?_⟩
  · have sum := HasCirc.add (s := 0) (t := 0) (f := fun p : (Str n → Str n) × Str n => p.2) (g := fun p => p.1 0)
      (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
    simpa using sum
  · rw [Law.pr_eq_one _ fun x => by simp]
    norm_num

/-- If the labels do not depend on the hidden bits, then comparing an entry with its label solves the hint problem. -/
theorem constant_map_has_solver {m L : ℕ} (large : 4 ≤ L) (labels : Fin m → Str L) :
    HasSolver (fun _ => labels) L := by
  intro q
  let A (Y : Fin m → F2 → Str L) : F2 := if Y q 1 = labels q then 1 else 0
  have size : HasCirc A L := by
    simpa using (hasCirc_eq_const (labels q)).comp_proj (f := fun Y : Fin m → F2 → Str L => Y q 1) (by fun_prop)
  have small : 1 / (L : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  refine ⟨.pure A, by simpa using size, fun hidden => ?_⟩
  change _ ≤ (unif (Fin m → F2 → Str L)).pr fun noise =>
    A (fun q b => if b = hidden q then labels q else noise q b) = hidden q
  -- The answer is right unless the uniform entry happens to be the label.
  have coincidence : (unif (Fin m → F2 → Str L)).pr (fun noise => noise q 1 = labels q) ≤ 1 / 4 := by
    have uniform : (law fun noise : Fin m → F2 → Str L => noise q 1) = unif (Str L) :=
      (law_comp (law_apply (K := fun _ => F2 → Str L) q) fun f => f 1).trans (law_apply (K := fun _ : F2 => Str L) 1)
    rw [pr_eq_of_unif uniform]
    have many : 4 ≤ Fintype.card (Str L) := by simpa using large.trans Nat.lt_two_pow_self.le
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast many)
  refine le_trans ?_ (Law.pr_mono _ (E := fun noise => ¬noise q 1 = labels q) fun noise differ => ?_)
  · rw [Law.pr_not]
    linarith
  · rcases F2.eq_zero_or_one (hidden q) with bit | bit <;> simp [A, bit, differ]

end ShallowCiphers
