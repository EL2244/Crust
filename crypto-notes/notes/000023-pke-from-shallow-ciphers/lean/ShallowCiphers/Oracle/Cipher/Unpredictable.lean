import ShallowCiphers.Oracle.BitFixing
import Shared.Cryptography.Ideal.Distinguishing
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Probability.Part

/-! # One predictor fails for almost all oracles

The oracle has an independent uniform *row* for each key, and the cipher under the key k uses only the row of k. A
predictor reads few rows and few ciphertexts. Unless it happens to read the row of the key, these ciphertexts are just
random blocks, which say nothing about the key or about another ciphertext. This remains so if a few rows are fixed, so
by bit fixing it holds with a probability that is exponentially close to 1. -/

noncomputable section
namespace ShallowCiphers
open Cryptography Function

/-- A predictor guesses the ciphertext of x from Z rows and from the entries of the codebook at l fixed plaintexts. -/
structure QueryPredictor (Key Row Block : Type) (Z l : ℕ) where
  guess : (Key → Row) → (Block → Block) → Block → Block
  reads : ∀ codebook x, HasQueries (guess · codebook x) Z
  chosen : Finset Block
  few : chosen.card ≤ l
  only_chosen : ∀ R x, DependsOn (guess R · x) chosen

private theorem pr_mem_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {S : Finset Ω} {n : ℕ} (few : S.card ≤ n) :
    (unif Ω).pr (· ∈ S) ≤ n / Fintype.card Ω := by
  rw [pr_unif_mem]
  gcongr

/-- A row that is not among the fixed ones may be drawn afresh. -/
theorem given_resample {Key Row : Type} [DecidableEq Key] [Finite Key] [Finite Row] [Nonempty Row] {τ : List (Key × Row)}
    {k : Key} (possible : Possible (unif (Key → Row)) τ) (fresh : k ∉ τ.map Prod.fst) :
    ((given (unif (Key → Row)) τ).bind fun R => law (update R k)) = given (unif (Key → Row)) τ := by
  obtain ⟨R₀, drawn, agrees⟩ := possible
  rw [unif_fun] at drawn ⊢
  rw [given_pi drawn agrees]
  conv_rhs => rw [← Law.pi_resample_one _ k]
  simp only [Law.map_bind, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun R => Law.map_congr _ fun row => funext fun i => ?_
  by_cases same : i = k
  · simp only [same, update_self, ite_eq_right fresh]
  · simp only [update_of_ne same]

namespace QueryPredictor
variable {Key Row Block : Type} {Z l P : ℕ} {ε : ℝ} {E : Row → Block → Block} (A : QueryPredictor Key Row Block Z l)

/-- The predictor finds the ciphertext of x under the key k. -/
def Wins (E : Row → Block → Block) (R : Key → Row) (k : Key) (x : Block) : Prop := A.guess R (E (R k)) x = E (R k) x

/-- The guess is right for some value of the row of k. -/
def CanGuess [DecidableEq Key] (R : Key → Row) (k : Key) (x : Block) (codebook : Block → Block) : Prop :=
  ∃ row, A.guess (update R k row) codebook x = codebook x

variable [Fintype Block] [Nonempty Block]

/-- A random codebook cannot be guessed outside the chosen plaintexts. -/
theorem random_codebook (R : Key → Row) :
    (unif Block).ex (fun x => (unif (Block → Block)).pr fun f => A.guess R f x = f x) ≤ (l + 1) / Fintype.card Block := by
  classical
  rw [add_comm, add_div]
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun x fresh => ?_).trans
    (add_le_add le_rfl (pr_mem_le A.few))
  refine (isPart_update (K := fun _ : Block => Block) x).pr_le fun f =>
    (Law.pr_mono _ fun c right => ?_).trans (pr_unif_eq (A.guess R f x)).le
  rw [update_self] at right
  exact right.symm.trans (A.only_chosen R x fun y mem => update_of_ne (ne_of_mem_of_not_mem mem fresh) ..)

variable [DecidableEq Key]

/-- The row of a random key is seldom read, so changing it does not help. -/
theorem random_key [Fintype Key] [Nonempty Key] (R : Key → Row) :
    (unif (Block × Key)).ex (fun p => (unif (Block → Block)).pr (A.CanGuess R p.2 p.1)) ≤
      Z / Fintype.card Key + (l + 1) / Fintype.card Block := by
  have each (x : Block) : (unif (Block → Block)).ex (fun f => (unif Key).pr (A.CanGuess R · x f)) ≤
      Z / Fintype.card Key + (unif (Block → Block)).pr fun f => A.guess R f x = f x := by
    refine Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun f wrong => ?_
    obtain ⟨reader, few, runs⟩ := A.reads f x
    refine (Law.pr_mono _ fun k ⟨row, right⟩ => by_contra fun unread => wrong ?_).trans (pr_mem_le (few.card_le R))
    have same := reader.run_congr (O := R) (O' := update R k row) fun i read =>
      update_of_ne (ne_of_mem_of_not_mem (List.mem_toFinset.2 read) unread) ..
    rw [runs, runs] at same
    exact same.symm.trans right
  rw [ex_unif_pair]
  refine (Law.ex_mono _ fun x => (Law.ex_comm ..).trans_le (each x)).trans ?_
  rw [Law.ex_add, Law.ex_const]
  exact add_le_add le_rfl (A.random_codebook R)

variable [Finite Row] [Nonempty Row]

/-- When the row of the key is drawn afresh, the codebook is as good as random. Only its entries at x and at the chosen
plaintexts matter. -/
theorem fresh_row (secure : QueryIndist (l + 1) ε (law E) (unif (Block → Block))) (R : Key → Row) (k : Key) (x : Block) :
    (unif Row).pr (fun row => A.CanGuess R k x (E row)) ≤ (unif (Block → Block)).pr (A.CanGuess R k x) + ε := by
  classical
  obtain ⟨test, same⟩ := dependsOn_iff_exists_comp.1 <|
    show DependsOn (A.CanGuess R k x) (insert x A.chosen : Finset Block) from fun f f' agree => by
      simp only [CanGuess, agree x (by simp),
        fun R => A.only_chosen R x fun y mem => agree y (Finset.mem_insert_of_mem mem)]
  have queries : HasQueries (A.CanGuess R k x) (l + 1) := by
    rw [same]
    exact ((HasQueries.pi fun y : (insert x A.chosen : Finset Block) => .query y.1).map test).mono
      (by rw [mul_one, Fintype.card_coe]; exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ A.few))
  exact (secure.close queries).pr_le id

variable [Fintype Key] [Nonempty Key]

/-- The predictor seldom wins, even if the list τ fixes P rows. -/
theorem seldom_wins (secure : QueryIndist (l + 1) ε (law E) (unif (Block → Block))) {τ : List (Key × Row)}
    (short : τ.length ≤ P) (possible : Possible (unif (Key → Row)) τ) :
    (given (unif (Key → Row)) τ).ex (fun R => (unif (Block × Key)).pr fun p => A.Wins E R p.2 p.1) ≤
      Z / Fintype.card Key + (l + 1) / Fintype.card Block + ε + P / Fintype.card Key := by
  have resample (p : Block × Key) : (given (unif _) τ).pr (fun R => A.Wins E R p.2 p.1) ≤ (given (unif _) τ).ex fun R =>
      (unif (Block → Block)).pr (A.CanGuess R p.2 p.1) + ε + if p.2 ∈ (τ.map Prod.fst).toFinset then 1 else 0 := by
    split_ifs with fixed
    · exact (Law.pr_le_one ..).trans <| Law.const_le_ex _ fun R =>
        le_add_of_nonneg_left (add_nonneg (Law.pr_nonneg ..) secure.nonneg)
    conv_lhs => rw [← given_resample possible (mt List.mem_toFinset.2 fixed), Law.pr_bind]
    refine Law.ex_mono _ fun R => ?_
    rw [add_zero, pr_law]
    exact (Law.pr_mono _ fun row wins => ⟨row, by simpa only [Wins, update_self] using wins⟩).trans
      (A.fresh_row secure R p.2 p.1)
  refine (Law.ex_comm ..).trans_le ((Law.ex_mono _ resample).trans ((Law.ex_comm ..).trans_le
    (Law.ex_le_const _ fun R => ?_)))
  rw [Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq, pr_unif_snd (· ∈ (τ.map Prod.fst).toFinset)]
  exact add_le_add (add_le_add (A.random_key R) le_rfl) (pr_mem_le ((List.toFinset_card_le _).trans (by simpa)))

/-- For all rows but a fraction 2^-σ, the predictor fails under some key. -/
theorem almost_never_predicts {σ : ℕ} (secure : QueryIndist (l + 1) (1 / 10) (law E) (unif (Block → Block)))
    (many_keys : 10 * (Z + σ * (1 + Z)) ≤ Fintype.card Key) (many_blocks : 10 * (l + 1) ≤ Fintype.card Block) :
    (unif (Key → Row)).pr (fun R => ∀ k, 99 / 100 ≤ (unif Block).pr (A.Wins E R k)) ≤ 1 / 2 ^ σ := by
  have tenth {a b : ℕ} (le : 10 * a ≤ b) : (a : ℝ) / b ≤ 1 / 10 :=
    div_le_of_le_mul₀ b.cast_nonneg (by norm_num) (by linarith [show (10 : ℝ) * a ≤ b by exact_mod_cast le])
  have keys := tenth many_keys
  have blocks := tenth many_blocks
  rw [Nat.cast_add, add_div] at keys
  rw [Nat.cast_succ] at blocks
  rw [← one_div_pow]
  refine bit_fixing (unif (Block × Key)) (T := 1 + Z) (b := 99 / 100) (by norm_num) (by norm_num) fun τ short possible =>
    ⟨fun p R => A.Wins E R p.2 p.1, fun p => ?_, fun R predicts => ?_, by linarith [A.seldom_wins secure short possible]⟩
  · -- To see whether the predictor wins, read the row of the key and the rows that it asks for.
    exact (HasQueries.query p.2).bind fun row => (A.reads (E row) p.1).map (· = E row p.1)
  · rw [pr_unif_prod]
    exact (Law.const_le_ex (unif Key) predicts).trans_eq (Law.ex_comm ..)

end QueryPredictor
end ShallowCiphers
