import EKEM.Hashing.Reading
import EKEM.Hashing.Expand
import EKEM.Scheme.Keys
import EKEM.Scheme.Regular
import EKEM.Scheme.Graph

/-! # Keys from the hash function

Proposition 10.3 is about a uniform matrix and uniform halves. Here it is carried over to those that the scheme takes
from its hash function. -/

noncomputable section
namespace EKEM

variable {H : Hash} {seed : List Bool} {g : Mask n} {sk : SecretKey}

theorem keyGenWith_eq : keyGenWith H seed g =
    (readMatrix (H (header 9 seed))).bind fun M => makeKey seed (graph M.1 M.2) g := by
  rw [keyGenWith, expand]
  cases readMatrix (H (header 9 seed)) <;> rfl

theorem source_eq {M : FirstCode} (read : readMatrix (H (header 9 seed)) = some M)
    (key : makeKey seed (graph M.1 M.2) g = some sk) :
      sk.pk.source H = ⟨sk.pk, graph M.1 M.2, graph sk.pk.T sk.pk.t⟩ := by
  rw [PublicKey.source, (makeKey_spec key).2.1, expand, read]
  rfl

theorem honest_of_keyGenWith (h : keyGenWith H seed g = some sk) : sk.pk.Honest H ∧ sk.pk.seed = seed := by
  obtain ⟨M, read, key⟩ := Option.bind_eq_some_iff.1 (keyGenWith_eq ▸ h)
  obtain ⟨valid, same, -⟩ := makeKey_spec key
  refine ⟨⟨valid.pk, ?_, fun K c S => ?_⟩, same⟩ <;> rw [source_eq read key]
  · rw [same, expand, read]
    rfl
  · exact valid_of_makeSpaces (isSelfDual_graph (readMatrix_eq_some.1 read).1.1 _) (isSelfDual_graph valid.pk.skew _)
      (Sorting.card_top _) (Sorting.card_top _)

theorem honestSource_eq : honestSource H seed g = (keyGenWith H seed g).map (·.pk.source H) := by
  rw [honestSource, keyGenWith_eq, expand]
  cases read : readMatrix (H (header 9 seed)) with
  | none => rfl
  | some M => exact Option.map_congr fun sk key => (source_eq read key).symm

/-- The probability, over the coins of an encryption, that something aborts or the message is no candidate. -/
def failure (H : Hash) (seed : List Bool) (g : Mask n) : ℝ :=
  (unif Coins).pr fun c => ¬ ∃ sk, keyGenWith H seed g = some sk ∧ sk.Decrypts H c

theorem ex_failure_le (length : seed.length = 512) (g : Mask n) : (randomOracle maxQuery).ex (failure · seed g) ≤
    1.001 * (uniformMatrix.ex fun T => (uniformHalf.prod uniformHalf).pr fun p => Fails T g p.1 p.2) + 1 / 2 ^ 500 := by
  let bound (M : FirstCode) : ℝ := (sortedHalf.prod sortedHalf).pr fun p => Fails M.1 g p.1 p.2
  have sorted (M) : bound M ≤ 1.001 * (uniformHalf.prod uniformHalf).pr fun p => Fails M.1 g p.1 p.2 := by
    have small : (1 : ℝ) / 2 ^ 340 ≤ 1 / 2 ^ 20 := by gcongr <;> norm_num
    have inside := sortedHalf_inside.2
    generalize (1 : ℝ) / 2 ^ 340 = ε at small inside
    have := (inside.prod inside (by linarith)).pr fun p => Fails M.1 g p.1 p.2
    have near : 0.9999 * bound M ≤ (1 - ε) * (1 - ε) * bound M :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (Law.pr_nonneg ..)
    linarith [show 0 ≤ bound M from Law.pr_nonneg ..]
  calc (randomOracle maxQuery).ex (failure · seed g)
    _ ≤ (randomOracle maxQuery).ex fun H => (readMatrix (H (header 9 seed))).elim 1 bound := by
      refine Law.ex_mono _ fun H => ?_
      cases read : readMatrix (H (header 9 seed)) with
      | none => exact Law.pr_le_one ..
      | some M =>
        simp only [Option.elim_some, bound, ← law_halves, pr_law]
        refine Law.pr_mono _ fun c => mt fun completes => ?_
        obtain ⟨sk, -, key, -⟩ := completes seed M.2 0 length
        refine ⟨sk, by rwa [keyGenWith_eq, read], fun K => ?_⟩
        obtain ⟨sk', S, key', rest⟩ := completes seed M.2 K length
        obtain rfl := Option.some.inj (key.symm.trans key')
        exact ⟨S, by rwa [source_eq read key]⟩
    _ = randomValue.ex fun s => (readMatrix s).elim 1 bound := by
      rw [ex_update (x := header 9 seed) (by rw [length_header, maxQuery_def]; omega)]
      simp only [Function.update_self, Law.ex_const, randomValue, Law.ex_map]
    _ = randomValue.ex fun s => (readMatrix s).elim 1 fun _ => uniformFirst.ex bound := by
      refine (ex_plant _).trans (Law.ex_congr _ fun s => ?_)
      rw [Law.ex_congr_support _ fun M h => by rw [readMatrix_plant (admissible_of_mem_uniformFirst h)]]
      cases readMatrix s <;> simp
    _ ≤ uniformFirst.ex bound + randomValue.pr (readMatrix · = none) := by
      refine Law.ex_le_add_pr _ (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (fun s => ?_) fun s => ?_ <;>
        cases readMatrix s
      exacts [le_rfl, Law.ex_le_const _ fun _ => Law.pr_le_one .., fun h => absurd rfl h, fun _ => le_rfl]
    _ ≤ _ := by
      refine add_le_add ((Law.ex_mono _ sorted).trans_eq ?_) pr_readMatrix_aborts
      simp only [uniformFirst, Law.ex_prod, Law.ex_const, Law.ex_const_mul]

end EKEM
