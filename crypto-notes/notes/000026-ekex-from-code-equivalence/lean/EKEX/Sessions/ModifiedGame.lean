import EKEX.Sessions.Seeds
import EKEX.Sessions.Settled
import EKEX.Sessions.Strategies
import Shared.Probability.Birthday

/-! # The game without seeds and collisions

Eve would have to find a seed of 512 bits to notice that the coins come from the hash function, and tags rarely collide.
So we may give the parties uniform coins, and let the coins settle each session. -/

noncomputable section
namespace EKEX
open Function
set_option exponentiation.threshold 600

/-- One pair for each session, or one element for each session and role. -/
def byRole {J A : Type} : (J × Bool → A) ≃ (J → A × A) := (Equiv.curry J Bool A).trans (.piCongrRight fun _ => .boolArrowEquivProd A)

namespace Implementation
variable {P : Protocol} (I : Implementation P) {n : ℕ} (eve : Strategy (Fin n → I.Transcript) n)

/-- What Eve is shown of the results `R`, if the sessions in `S` answer a Test with a random key. -/
def shownOf (S : Finset (Fin n)) (random : Fin n → Key) (R : Fin n → I.Result) : (Fin n → I.Transcript) × Keys n :=
  (fun j => (R j).transcript, fun j test => (R j).bobKey.map fun key => if test ∧ j ∈ S then random j else key)

/-- The modified game. It is the real one for `S = ∅`, and the random one if `S` has all sessions. -/
def modified (S : Finset (Fin n)) : ℝ :=
  (unif (Fin n → Key)).ex fun random => ((law I.play).iid (Fin n)).ex fun plays => (unif Hash).ex fun H =>
    uncurry (eve H) (I.shownOf S random fun j => I.settled H (plays j))

variable {eve} {q : ℝ} {asked : Finset (Fin n)} (ordinary : eve.Ordinary q asked) (hn : n ≤ 2 ^ 32)
  (view : (Fin n → I.Result) → (Fin n → I.Transcript) × Keys n)
include ordinary hn

/-- Eve hardly notices if uniform coins replace those that come from the seeds. -/
theorem seeds_look_uniform :
    |((unif Hash).ex fun H => (unif (Fin n → Seed × Seed)).ex fun seeds =>
        uncurry (eve H) (view fun j => I.session H (seeds j))) -
      ((law I.play).iid (Fin n)).ex fun plays => (unif Hash).ex fun H =>
        uncurry (eve H) (view fun j => I.derive H (plays j).1 (plays j).2 (List.finRange 8))| ≤
      1 / 2 ^ 446 + 2 * q * (1 / 2 ^ 239) := by
  have hn : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hn
  have parties : (Fintype.card (Fin n × Bool) : ℝ) ≤ 2 ^ 33 := by simp; linarith
  let seen (H : Hash) (c : Fin n × Bool → Coins) :=
    view fun j => I.derive H (I.play (byRole c j)).1 (I.play (byRole c j)).2 (List.finRange 8)
  let planted (seed : Fin n × Bool → Seed) : ℝ := (unif Hash).ex fun H => (unif (Fin n × Bool → Coins)).ex fun c =>
    uncurry (eve (plant Prod.snd seed H c)) (seen H c)
  refine (abs_sub_le _ ((unif (Fin n × Bool → Seed)).ex planted) _).trans (add_le_add ?_ ?_)
  · -- If the seeds are distinct, planting uniform coins gives the same game.
    classical
    rw [Law.ex_comm, ← ex_unif_equiv byRole]
    refine (Law.abs_ex_sub_le _ (e := fun seed => if ¬Injective seed then 1 else 0) fun seed => ?_).trans ?_
    · split_ifs with inj
      · have := ex_coins Prod.snd seed (fun _ _ _ e => inj e) fun H c => uncurry (eve H) (seen H c)
        simp only [seen, derive_plant] at this
        exact (abs_eq_zero.2 (sub_eq_zero.2 this)).le
      · exact abs_sub_le_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => ordinary.nonneg ..)
          (Law.ex_le_const _ fun _ => ordinary.le_one ..)
          (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => ordinary.nonneg ..)
          (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => ordinary.le_one ..)
    · rw [← Law.pr_eq]
      refine pr_not_injective.trans ?_
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc _ ≤ (2 ^ 33 : ℝ) ^ 2 / (2 ^ 512 : ℕ) := by gcongr
        _ = _ := by norm_num
  · -- Eve does not notice the planting.
    rw [Law.iid, ← law_pi_eq_pi fun _ => I.play, ex_law, ← ex_unif_equiv (byRole (A := Coins)),
      Law.ex_comm (unif (Fin n × Bool → Coins)), Law.ex_comm (unif (Fin n × Bool → Seed))]
    refine Law.abs_ex_sub_le_const _ fun H => ?_
    rw [Law.ex_comm]
    refine Law.abs_ex_sub_le_const _ fun c => ?_
    have := ordinary.insensitive H (seen H c).1 (seen H c).2 (law fun seed => plant Prod.snd seed H c) (1 / 2 ^ 239)
      (by positivity) (by norm_num) fun p => (pr_plant_ne Prod.snd H c p).trans <|
        (mul_le_mul_of_nonneg_right parties (by positivity)).trans (by norm_num)
    rw [ex_law] at this
    refine le_trans ?_ ((Law.abs_ex_le _ _).trans this)
    rw [Law.ex_sub, Law.ex_const]
    exact le_rfl

theorem collisions_are_rare (hW : P.runs ≤ 696) (plays : Fin n → I.Play) :
    |((unif Hash).ex fun H => uncurry (eve H) (view fun j => I.derive H (plays j).1 (plays j).2 (List.finRange 8))) -
      (unif Hash).ex fun H => uncurry (eve H) (view fun j => I.settled H (plays j))| ≤ 2 ^ 32 * (3 / 2 ^ 221) := by
  classical
  refine (Law.abs_ex_sub_le _ (e := fun H => if ∃ j, I.Collides H (plays j) then 1 else 0) fun H => ?_).trans ?_
  · split_ifs with collides
    · exact abs_sub_le_of_nonneg_of_le (ordinary.nonneg ..) (ordinary.le_one ..) (ordinary.nonneg ..) (ordinary.le_one ..)
    · simp only [fun j => I.derive_eq_settled (not_exists.1 collides j), sub_self, abs_zero, le_refl]
  · rw [← Law.pr_eq]
    refine (Law.pr_exists_le_card_mul_const _ fun j => I.pr_collides hW (plays j)).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; exact_mod_cast hn) (by positivity)

theorem game_near_modified (hW : P.runs ≤ 696) (real : Bool) :
    |I.game eve real - I.modified eve (if real then ∅ else .univ)| ≤ q / 2 ^ 238 + 7 / 2 ^ 190 := by
  have same : I.game eve real = (unif (Fin n → Key)).ex fun random => (unif Hash).ex fun H =>
      (unif (Fin n → Seed × Seed)).ex fun seeds =>
        uncurry (eve H) (I.shownOf (if real then ∅ else .univ) random fun j => I.session H (seeds j)) := by
    rw [Law.ex_comm (unif (Fin n → Key)), game]
    refine Law.ex_congr _ fun H => ?_
    rw [Law.ex_comm]
    cases real <;> simp [shownOf]
  rw [same]
  refine Law.abs_ex_sub_le_const _ fun random => ?_
  refine ((abs_sub_le _ _ _).trans (add_le_add (I.seeds_look_uniform ordinary hn (I.shownOf _ random))
    (Law.abs_ex_sub_le_const _ (I.collisions_are_rare ordinary hn (I.shownOf _ random) hW)))).trans ?_
  linarith

end Implementation
end EKEX
