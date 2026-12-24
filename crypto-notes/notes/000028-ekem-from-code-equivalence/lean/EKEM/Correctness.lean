import EKEM.Correctness.Failure
import EKEM.Hashing.Failure
import EKEM.Scheme.KeyEncoding
import EKEM.Statements

/-! # Correctness (Section 10)

Proposition 10.3, which is `pr_fails`, says that the message is almost always a candidate. Decapsulation then picks it
out, unless another message has the same tag. -/

noncomputable section
namespace EKEM

set_option exponentiation.threshold 600

/-- Proposition 10.3, for the matrix and the halves that come from the hash function. -/
theorem ex_failure {seed : List Bool} (length : seed.length = 512) (g : Mask n) :
    (randomOracle maxQuery).ex (failure · seed g) ≤ 0.54 / 2 ^ 370 := by
  linarith [ex_failure_le length g, pr_fails g]

/-- With these random choices nothing aborts, and the receiver obtains the sender's key. -/
def Agrees (H : Hash) (seed : List Bool) (g : Mask n) (K : Message) : Prop :=
  ∃ sk, keyGenWith H seed g = some sk ∧ ∃ ct key, encapsWith H sk.pk.encode K = some (ct, key) ∧
    decaps H sk ct = some key

theorem agrees_of_decrypts {base : Hash} {seed g sk} {K : Message} {T : Pair → Page}
    (made : keyGenWith base seed g = some sk)
    (good : sk.Decrypts base (T (sk.pk.pair base K)).coins) (distinct : DistinctTags T (sk.pk.pair base 0).1) :
    Agrees (withPages base T) seed g K := by
  have honest := (honest_of_keyGenWith made).1
  obtain ⟨ct, eq⟩ : ∃ ct, sk.pk.encryptOn base K (T (sk.pk.pair base K)) = some ct :=
    let ⟨_, h, _⟩ := good K
    ⟨_, congrArg (Option.map _) h⟩
  refine ⟨sk, by rwa [keyGenWith_withPages], ct, _, ?_,
    (decaps_eq_some honest distinct).2 ⟨K, good.finds honest eq, eq, rfl⟩⟩
  simp only [encapsWith, decodeKey_encode honest.valid, Option.bind_eq_bind, Option.bind_some, honest.encrypt_eq, eq,
    sharedKey_withPages, Option.pure_def]

theorem pr_not_agrees {seed : List Bool} (length : seed.length = 512) (g : Mask n) (K : Message) :
    (randomOracle maxQuery).pr (¬ Agrees · seed g K) ≤ 1 / 2 ^ 370 := by
  have fixed (base : Hash) :
      (unif _).pr (fun T => ¬ Agrees (withPages base T) seed g K) ≤ failure base seed g + 1 / 2 ^ 592 := by
    cases made : keyGenWith base seed g with
    | none =>
      rw [failure, (unif Coins).pr_eq_one (by simp [made])]
      exact (Law.pr_le_one ..).trans (by norm_num)
    | some sk =>
      rw [failure, ← pr_unif_comp (law_comp (law_apply (K := fun _ => Page) (sk.pk.pair base K)) Prod.fst |>.trans
        (law_fst_of_bijective Function.bijective_id))]
      refine (Law.pr_le_add _ fun T h => not_and_or.1 ?_).trans
        (add_le_add le_rfl (pr_not_distinctTags (sk.pk.pair base 0).1))
      rintro ⟨⟨sk', made', good⟩, distinct⟩
      obtain rfl := Option.some.inj (made.symm.trans made')
      exact h (agrees_of_decrypts made good distinct)
  refine (ex_withPages _).trans_le ((Law.ex_mono _ fixed).trans ?_)
  rw [Law.ex_add, Law.ex_const]
  linarith [ex_failure length g]

theorem success_eq : eKEM.success = (randomString 512).ex fun seed => (unif _).ex fun g => (unif _).ex fun K =>
    (randomOracle maxQuery).pr (Agrees · seed g K) := by
  simp only [Law.pr, Law.ex_comm _ (randomOracle maxQuery)]
  refine Law.ex_congr _ fun H => (randomString 512).ex_congr fun seed => (unif (Mask n)).ex_congr fun g => ?_
  simp only [Law.ex_pure]
  cases made : keyGenWith H seed g with
  | none => exact ((unif Message).pr_eq_zero (by simp [Agrees, made])).symm
  | some sk => exact (unif Message).pr_congr fun K => by simp [Agrees, made, eKEM]

/-- **Theorem 10.1.** -/
theorem correctness : Correctness := by
  rw [Correctness, success_eq]
  refine Law.const_le_ex_support _ fun seed h => Law.const_le_ex _ fun g => Law.const_le_ex _ fun K => ?_
  exact sub_le_comm.1 ((Law.pr_not ..).ge.trans (pr_not_agrees (length_of_mem_randomString h) g K))

end EKEM
