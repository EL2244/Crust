import EitherKEM.Combiner.Keys
import EitherKEM.Queries.Reprogramming
/-!
# Adding up

We write the games of Definition 9.1 in terms of runs. By Steps 2 and 3, Eve's advantage is then at most the sum of the
advantages of the two attackers, plus small terms. We keep the better attacker, with its best coins.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Coins PK CT Coins' PK' CT' Aux Hint : Type} {J h d : ℕ} {u : Usage} {δ : ℝ}

/-- An attacker whose hint is the function `told` of the two secrets ζ. -/
def asEve (accepts : (queries P CT (Unit ⊕ Unit) h d).Oracles → Bits (Input P PK Hint CT J) → ℝ)
    (told : Seed × Seed → Bits Hint) : Eve P PK CT J :=
  fun pk ζ ct key H D => accepts (twoOracles H D) (pk ⧺ told ζ ⧺ fun (c, i) => (ct c ⧺ key c) i)

namespace Hybrid
variable (S : Hybrid P Coins PK CT Coins' PK' CT' Aux) (told : Secrets Coins' J → Seed × Seed → Bits Hint)

/-- Eve's hint depends on the secrets of the other component and on both ζ, and on nothing else. -/
def hint (H : P.Hash) (σ : MasterSeed × MasterSeed) (x : Fin J → Coins × Coins') : Bits Hint :=
  told (σ.2, fun c => (x c).2) (S.hard.ζ H σ.1, S.other.ζ H σ.2)

variable [Finite Coins] [Nonempty Coins]

/-- The advantage of an attacker on the hard component. -/
def hardAdvantage (accepts : (queries P CT Unit h d).Oracles → Bits (Input P PK (Fin 320) CT J) → ℝ) : ℝ :=
  S.hard.advantage (fun H σ _ => S.hard.ζ H σ) accepts

/-- The games of the two attackers. -/
theorem game_attacker (eve : Eve P (PK ⊕ PK') (CT ⊕ CT') J) (ω' strings real) :
    S.hard.game (h := h) (d := d) (fun H σ _ => S.hard.ζ H σ) (S.attacker eve ω' strings) real =
      (unif (Secrets Coins J)).ex fun ω => (unif (Fin J → Key P)).ex fun key =>
        S.hard.average ω fun H a => S.reduction eve ω' strings H (bif real then a else { a with key }) := by
  simp only [KEM.game, elim_ex, Law.ex_comm (unif P.Hash), ex_unif_pair]
  refine Law.ex_congr _ fun σ => Law.ex_congr _ fun x => Law.ex_congr _ fun key => Law.ex_congr _ fun H => ?_
  dsimp only [Component.run]
  cases S.hard.keyPair H σ
  · rfl
  dsimp only [Option.elim, Option.map]
  refine (S.attacker_ignoresChallenges eve ω' strings _
    (twoOracles H fun q => (S.hard.decaps H σ q).1 ⧺ (S.hard.decaps H σ q).2) _ ?_ fun q new => ?_).trans ?_
  · rfl
  · exact ite_eq_right (not_exists.2 new)
  · cases real <;> rfl

/-- Eve's two games are close if neither attacker has much advantage. -/
theorem honest_games_close [Finite Aux] {eve : Eve P (PK ⊕ PK') (CT ⊕ CT') J}
    (observer : ∀ pk ζ ct key, Observer u (eve pk ζ ct key)) (few : J < 2 ^ min P.keyLength 320)
    (rarely : ∀ σ x, (unif P.Hash).pr (¬ S.hard.Agrees · σ x) ≤ δ) (ω') {most : ℝ}
    (small : ∀ strings, S.hardAdvantage (h := h) (d := d) (S.attacker eve ω' strings) ≤ most) :
    let game strings := (unif (Secrets Coins J)).ex fun ω => S.hard.average ω (S.honest eve ω' strings)
    |game none - (unif (Fin J → Key P)).ex fun strings => game (some strings)| ≤
      2 * most + u.combinerError P.keyLength J δ := by
  have chain {a b c x y : ℝ} (first : |a - b| ≤ x) (second : |b - c| ≤ y) : |a - c| ≤ x + y :=
    (abs_sub_le a b c).trans (add_le_add first second)
  simp only [hardAdvantage, KEM.advantage, game_attacker, Bool.cond_true, Bool.cond_false, Law.ex_const] at small
  -- Each of her games is close to an ideal one, and the two ideal games are the same.
  have each (strings) := chain
    ((unif (Secrets Coins J)).abs_ex_sub_le_const fun ω => S.real_keys ω ω' observer few rarely strings) <|
    chain (small strings) ((unif (Secrets Coins J)).abs_ex_sub_le_const fun ω => S.uniform_keys ω ω' observer strings)
  have real := each none
  have random := (unif (Fin J → Key P)).abs_ex_sub_le_const fun strings => each (some strings)
  rw [(Law.ex_congr _ fun ω => S.ideal_none (eve := eve) ω ω').trans (Law.ex_comm ..)] at real
  refine (chain real ((abs_sub_comm ..).trans_le random)).trans ?_
  show _ ≤ 2 * most + (2 * J * δ + 4 * J ^ 2 * headChance P + 12 * u.notices (J * headChance P))
  have part {x : ℝ} (nonneg : 0 ≤ x) : x / 2 ^ P.keyLength ≤ x * headChance P := by
    rw [headChance, mul_add, mul_one_div]
    exact le_add_of_nonneg_right (by positivity)
  linarith [part (sq_nonneg (J : ℝ)), u.notices_mono (part J.cast_nonneg),
    u.notices_nonneg (by positivity : (0 : ℝ) ≤ J / 2 ^ P.keyLength)]

variable [Finite Coins'] [Nonempty Coins']
  (accepts : (queries P (CT ⊕ CT') (Unit ⊕ Unit) h d).Oracles → Bits (Input P (PK ⊕ PK') Hint (CT ⊕ CT') J) → ℝ)

/-- The secrets of the two components are independent. -/
theorem ex_secrets (φ : MasterSeed × MasterSeed → (Fin J → Coins × Coins') → ℝ) :
    (unif _).ex (fun σ => (unif _).ex fun x => φ σ x) = (unif (Secrets Coins' J)).ex fun ω' =>
      (unif (Secrets Coins J)).ex fun ω => φ (ω.1, ω'.1) fun c => (ω.2 c, ω'.2 c) :=
  let regroup : Secrets Coins' J × Secrets Coins J ≃ (MasterSeed × MasterSeed) × (Fin J → Coins × Coins') :=
    ⟨fun p => ((p.2.1, p.1.1), fun c => (p.2.2 c, p.1.2 c)),
      fun p => ((p.1.2, fun c => (p.2 c).2), (p.1.1, fun c => (p.2 c).1)), fun _ => rfl, fun _ => rfl⟩
  (((ex_unif_pair _).symm.trans (ex_unif_equiv regroup fun p => φ p.1 p.2)).trans (ex_unif_pair _)).symm

/-- Eve's games. -/
theorem game_eq (real) : S.kem.game (S.hint told) accepts real =
    (unif (Secrets Coins' J)).ex fun ω' => (unif (Fin J → Key P)).ex fun strings => (unif (Secrets Coins J)).ex fun ω =>
      S.hard.average ω (S.honest (asEve accepts (told ω')) ω' (bif real then none else some strings)) := by
  simp only [KEM.game, elim_ex, Law.ex_comm (unif P.Hash)]
  rw [ex_secrets]
  refine Law.ex_congr _ fun ω' => (Law.ex_comm ..).trans <|
    Law.ex_congr _ fun strings => Law.ex_congr _ fun ω => Law.ex_congr _ fun H => ?_
  unfold honest
  simp only [KEM.oracles_eq, kem, hybrid, play, Component.run]
  cases S.hard.keyPair H ω.1 <;> cases S.other.keyPair H ω'.1 <;> cases real <;> rfl

/-- **Theorem 10.4, without the cost.** -/
theorem exists_attacker [Finite Aux] (observer : ∀ y, Observer u fun H D => accepts (twoOracles H D) y)
    (few : J < 2 ^ min P.keyLength 320) (rarely : ∀ σ x, (unif P.Hash).pr (¬ S.hard.Agrees · σ x) ≤ δ) (h' d' : ℕ) :
    ∃ ω' strings, S.kem.advantage (S.hint told) accepts ≤
      2 * S.hardAdvantage (h := h') (d := d') (S.attacker (asEve accepts (told ω')) ω' strings) +
        u.combinerError P.keyLength J δ := by
  obtain ⟨best, is_best⟩ := Finite.exists_max fun coins : Secrets Coins' J × Option (Fin J → Key P) =>
    S.hardAdvantage (h := h') (d := d') (S.attacker (asEve accepts (told coins.1)) coins.1 coins.2)
  refine ⟨best.1, best.2, ?_⟩
  simp only [KEM.advantage, game_eq, Bool.cond_true, Bool.cond_false, Law.ex_const]
  exact Law.abs_ex_sub_le_const _ fun ω' => S.honest_games_close (eve := asEve accepts (told ω'))
    (fun _ _ _ _ => observer _) few rarely ω' fun strings => is_best (ω', strings)

end Hybrid
end EitherKEM.Combiner
