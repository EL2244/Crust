import Garbling.Separation.Few
import Garbling.Separation.Games
import Shared.LinearAlgebra.Growth

/-!
# The oracle gives a secure implementation (Lemma 7.4)

One adversary wins one game on so few tables that we can afford a union bound over all games and all advice.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Filter Shared

/-- A randomized adversary against `X` that may ask all four kinds of query, `Reveal` included. It receives the game,
its advice and the challenge, and its cost is polynomial in the lengths of the first two. -/
structure Adversary (X : Primitive) where
  algorithm (game : X.Game) (advice challenge : List Bool) : Law (QueryAlg EveQuery Answer (List Bool))
  cost : ∃ d : ℕ, ∀ game advice challenge, ∀ alg ∈ (algorithm game advice challenge).support,
    alg.CostsAtMost EveQuery.length ((X.size game + advice.length + 2) ^ d)

/-- The law of the adversary's answer, when the oracle is `O`. -/
def Adversary.run {X : Primitive} (B : Adversary X) (O : EveQuery → Answer) (game : X.Game)
    (advice challenge : List Bool) : Law (List Bool) := (B.algorithm game advice challenge).map (·.run O)

theorem superpolynomial_two_pow : Superpolynomial (2 ^ ·) := fun c =>
  ((tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).eventually (gt_mem_nhds one_pos)).mono fun n lt => by
    exact_mod_cast ((div_lt_one (by positivity)).1 lt).le

variable {L : Language lengths} {blind : Bool} {mode : Mode}

/-- One adversary of cost `h` wins one game with advantage `1 / w` on at most a fraction `2 ^ (-b)` of the tables. -/
theorem game_rare (matching : blind → mode = .blind) {D : Table → List Bool → Law (List Bool)} {n h w b : ℕ}
    (cheap : ∀ c, RandomLocal (format L) (D · c) h) (pos : 0 < w) (game : Game blind)
    (size : (withGarbling L blind).size game ≤ n) (short : 180 * (n * n) + 8 ≤ h)
    (large : LargeEnough ((withGarbling L blind).parameter game) h w (b + 1)) :
    Rare mode (fun H => 1 / w ≤ (withGarbling L blind).advantage (ofTable L H) (D H) game) (1 / 2 ^ b) := by
  have half : (1 : ℝ) / 2 ^ (b + 1) + 1 / 2 ^ (b + 1) ≤ 1 / 2 ^ b := le_of_eq (by rw [pow_succ]; field_simp; norm_num)
  have wrapped (ι : Shape) (le : ι.unary ≤ n) : 18 * (wrap ι).u ≤ h := by
    have := u_wrap_le ι; have := Nat.mul_le_mul le le; omega
  rcases game with κ | ⟨ι, C, x⟩ | ⟨ι, promised⟩
  · exact (oneWayness_rare cheap pos (κ := κ) (by have : κ ≤ n := size; have := Nat.le_mul_self n; omega) large).mono
      (fun _ => id) ((le_add_of_nonneg_left (by positivity)).trans half)
  · exact (privacy_rare cheap pos (wrapped ι size) large C x).mono (fun _ => id) half
  · exact matching promised ▸ (blindness_rare cheap pos (wrapped ι size) large).mono (fun _ => id) half

/-- For large `κ`, it is rare for a table to give `B` an advantage of `κ ^ (-c)` with any game and advice of size
`κ ^ c`. -/
theorem advantage_rare (matching : blind → mode = .blind) (B : Adversary (withGarbling L blind)) (c : ℕ) :
    ∀ᶠ κ in atTop, Rare mode (fun H => ∃ game advice,
      (withGarbling L blind).parameter game = κ ∧ (withGarbling L blind).size game + advice.length ≤ κ ^ c ∧
      1 / (κ : ℝ) ^ c ≤
        (withGarbling L blind).advantage (ofTable L H) (B.run (eveOracle (format L) H) game advice) game)
      (1 / (κ : ℝ) ^ 2) := by
  obtain ⟨d, cost⟩ := B.cost
  -- The cost `h` of a game and the length `b` of its description are polynomial, and so far below `2 ^ κ`.
  obtain ⟨h, h_poly, h_eq⟩ : ∃ h, PolyBounded h ∧ ∀ κ, h κ = 2 * (κ ^ c + 2) ^ d + (180 * (κ ^ c * κ ^ c) + 8) :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  obtain ⟨b, b_poly, b_eq⟩ : ∃ b, PolyBounded b ∧ ∀ κ, b κ = 6 * κ ^ c + 2 + (κ ^ c + 1) + κ * 2 + 1 :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  have large : ∀ᶠ κ in atTop, LargeEnough κ (h κ) (κ ^ c) (b κ) :=
    (superpolynomial_two_pow.eventually_gt (f := fun κ =>
      (6 * (2 * κ ^ c * b κ * (3 * h κ)) + 9 * h κ + 4 * h κ * h κ + 8) * (4 * κ ^ c)) (by fun_prop)).mono
      fun _ => le_of_lt
  filter_upwards [large, eventually_gt_atTop 0] with κ large pos
  let allowed (p : Game blind × List Bool) : Prop :=
    (withGarbling L blind).parameter p.1 = κ ∧ (withGarbling L blind).size p.1 + p.2.length ≤ κ ^ c
  have few : Few allowed (6 * κ ^ c + 2 + (κ ^ c + 1)) := ((Few.game L blind _).prod (Few.string _)).mono
    (fun p h => ⟨(Nat.le_add_right _ _).trans h.2, (Nat.le_add_left _ _).trans h.2⟩) le_rfl
  have cheap (p) (ok : allowed p) (challenge) :
      RandomLocal (format L) (fun H => B.run (eveOracle (format L) H) p.1 p.2 challenge) (h κ) :=
    ⟨_, B.algorithm p.1 p.2 challenge, _, fun alg mem => (local_eve ((cost _ _ _ alg mem).mono
      (Nat.pow_le_pow_left (Nat.add_le_add_right ok.2 2) d))).mono (by rw [h_eq]; omega), fun _ => rfl⟩
  refine (few.rare (b := κ * 2) fun p ok => game_rare matching (cheap p ok) (Nat.pow_pos (n := c) pos) p.1
    ((Nat.le_add_right _ _).trans ok.2) (by rw [h_eq]; omega) (by rw [ok.1, ← b_eq]; exact large)).mono ?_ ?_
  · rintro H ⟨game, advice, parameter, size, wins⟩
    exact ⟨(game, advice), ⟨parameter, size⟩, by rw [Nat.cast_pow]; exact wins⟩
  · have : (0 : ℝ) < κ := by exact_mod_cast pos
    rw [pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ this.le (by exact_mod_cast Nat.lt_two_pow_self.le) 2)

/-- **Lemma 7.4.** For almost every collision-free table `H`, the adversary does not break `P_H`, whatever its advice.
Blindness is promised only if the oracle is the blind one. -/
theorem secure_against_reveal (matching : blind → mode = .blind) (B : Adversary (withGarbling L blind)) :
    ∀ᵐ H ∂randomTable mode, CollisionFree 0 H →
      ¬(withGarbling L blind).BrokenBy (ofTable L H) (B.run (eveOracle (format L) H)) := by
  filter_upwards [MeasureTheory.ae_all_iff.2 fun c => ae_eventually_avoids (advantage_rare matching B c)] with H safe
  exact fun free ⟨c, often⟩ => often ((safe c).mono fun _ avoids wins => avoids ⟨free, wins⟩)

end Garbling.Separation
