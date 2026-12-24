import ShortCollisions.Definitions

/-!
# What is proved

Each statement begins with its absolute constant `c`, and every division is in the reals. An adversary has `S` bits of advice and `T`
queries, a message has at most `B` blocks, and there are `N` hash values.

Each of the four sections ends with a known attack. These lower bounds test the definitions: an upper bound would be worthless if the
adversaries were too weak or the game too hard.
-/

noncomputable section
namespace ShortCollisions
open Cryptography

/-! ## The selection lemma -/

/-- **A useful value is hard to pick out from among many random ones.** A random function has been conditioned on an event of
probability `2⁻ˢ`, and an earlier computation has received up to `S T` of its values. With `S` bits and `T` queries, one can point to
such a value among `D ≤ T` targets with probability only about `(S + s + D) T / N`, although the targets include one with
probability up to `D S T / N`. (For permutations and hints of varying length, see `Selection/Selectors.lean`.) -/
def SelectionLemma : Prop := ∃ c : ℝ, ∀ (N M S T D s : ℕ) [NeZero N] [NeZero M], Admissible N S T D →
  ∀ μ : Law (Fin M → Fin N), (∀ E, μ.pr E ≤ 2 ^ s * (unif (Fin M → Fin N)).pr E) →
  ∀ earlier : QueryAlg (Fin M) (Fin N) Unit, earlier.AtMost (S * T) →
    let L := lg (4 * N * M)
    (selectionGame μ earlier D).advantage S T ≤ c * L ^ 4 * ((S + s + L * D) * T / N)

/-- **Two simple selectors attain that bound for `s = 0`**, up to logarithms, if the earlier computation asks `S T` distinct queries.
One guesses, and the other repeats `T` of those queries and compares their answers with its targets. -/
def SimpleSelectorsMatch : Prop := ∃ c > (0 : ℝ), ∀ (N M S T D : ℕ) [NeZero N], Admissible N S T D → S * T ≤ M →
  ∃ earlier : QueryAlg (Fin M) (Fin N) Unit, earlier.AtMost (S * T) ∧
    min 1 ((S + D) * T / N : ℝ) / c ≤ (selectionGame (unif _) earlier D).advantage S T

/-! ## Merkle–Damgård hashing -/

/-- **The main bound**: the conjectured one, and a further term `S² T³ / N²`. -/
def MainBound : Prop := ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B →
  (mdGame N M B).advantage S T ≤ c * lg N ^ 5 * stb N S T B + c * (S ^ 2 * T ^ 3 / N ^ 2)

/-- **The bound for very short messages.** The exponent `η` tends to zero when `B = N ^ o(1)`. -/
def ShortMessageBound : Prop := ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B → B * lg N ≤ N →
  let β := lg (B * lg N) / lg N
  let η := √(β * lg (2 / β))
  (mdGame N M B).advantage S T ≤ (N : ℝ) ^ (c * η) * (S * T / N) + c * (T ^ 2 / N)

/-- **The bound that reaches down to `B = T ^ (1/3)`.** It holds for every `h ≥ 1`. -/
def CubeRootBound : Prop := ∃ c : ℝ, ∀ (N M S T B h : ℕ) [NeZero N] [NeZero M], Admissible N S T B → 1 ≤ h →
  let κ : ℝ := S * T ^ 2 / N
  (mdGame N M B).advantage S T ≤
    (2 * h : ℝ) ^ (c * h) * lg N ^ 5 * (stb N S T B + √κ * (S * T / N) + κ * (S * T * B / N) ^ h)

/-- **The STB conjecture holds for `B ≥ √T`**, and in three ranges of limited advice. -/
def ConjectureAboveSquareRoot : Prop := ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B →
  T ≤ B ^ 2 ∨ S * T ^ 2 ≤ B * N ∨ S ^ 4 ≤ N ∨ S ^ 2 * T ≤ N →
    (mdGame N M B).advantage S T ≤ c * lg N ^ 5 * stb N S T B

/-- **It holds up to a factor `N ^ o(1)` for `B = N ^ o(1)`.** -/
def ConjectureForShortMessages : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N₀ : ℕ,
  ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B → N₀ ≤ N → B ≤ (N : ℝ) ^ δ →
    (mdGame N M B).advantage S T ≤ (N : ℝ) ^ ε * (S * T / N) + c * (T ^ 2 / N)

/-- **It holds for `B ≥ T ^ (1/3)` as long as `S T B ≤ N ^ (1 - δ)`**, with a constant that depends on `δ`. -/
def ConjectureAboveCubeRoot : Prop := ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B →
  T ≤ B ^ 3 ∨ S * T ^ 2 ≤ B ^ 2 * N ∨ S ^ 3 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → S * T * B ≤ (N : ℝ) ^ (1 - δ) →
    (mdGame N M B).advantage S T ≤ (6 / δ) ^ (c / δ) * lg N ^ 5 * stb N S T B

/-- **It holds up to a factor `N ^ o(1)` for all `B ≥ T ^ (1/3)`.** -/
def ConjectureAlmostAboveCubeRoot : Prop := ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N] [NeZero M], Admissible N S T B →
  T ≤ B ^ 3 ∨ S * T ^ 2 ≤ B ^ 2 * N ∨ S ^ 3 ≤ N →
    (mdGame N M B).advantage S T ≤ (2 : ℝ) ^ (c * √(lg N * lg (lg N))) * stb N S T B

/-- **The conjectured bound is attained** for `M ≥ N`, up to a logarithm. This is the attack of Akshima, Cash, Drucker and Wee, which
the paper quotes. -/
def AttackMatches : Prop := ∃ c > (0 : ℝ), ∀ (N M S T B : ℕ) [NeZero N], Admissible N S T B → 2 ≤ B → N ≤ M →
  min 1 (stb N S T B / lg N) / c ≤ (mdGame N M B).advantage S T

/-! ## The sponge

The outer parts form any finite abelian group `G`, with `R` elements. Here `N` is the number of inner parts. -/

/-- **The sponge STB conjecture holds for two blocks.** -/
def SpongeTwoBlocks : Prop := ∃ c : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (N S T : ℕ) [NeZero N], Admissible N S T 2 →
  let R := Fintype.card G
  (spongeGame G N 2).advantage S T ≤ c * lg (4 * N ^ 2 * R) ^ 5 * spongeStb R N S T 2

/-- **The bound for any number of blocks.** -/
def SpongeBound : Prop := ∃ c : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (N S T B : ℕ) [NeZero N], Admissible N S T B →
  let R := Fintype.card G
  (spongeGame G N B).advantage S T ≤
    c * lg (4 * N ^ 2 * R) ^ 5 * spongeStb R N S T B + c * max 1 (min (B : ℝ) (T / S)) * (S ^ 2 * T ^ 3 / N ^ 2)

/-- **Four ranges in which it gives the sponge STB conjecture.** -/
def SpongeConjectureCases : Prop := ∃ c : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (N S T B : ℕ) [NeZero N],
  Admissible N S T B → S * T ^ 2 ≤ N ∨ B * S ^ 2 * T ≤ N ∨ max S T * T ^ 2 ≤ B * N ∨ (T ≤ B ^ 2 ∧ T ^ 3 ≤ B * N) →
    let R := Fintype.card G
    (spongeGame G N B).advantage S T ≤ c * lg (4 * N ^ 2 * R) ^ 5 * spongeStb R N S T B

/-- **The conjectured bound is attained**, up to a logarithm. This is the attack of Freitag, Ghoshal and Komargodski, which the paper
quotes. So `SpongeTwoBlocks` is tight up to logarithms. -/
def SpongeAttackMatches : Prop := ∃ c > (0 : ℝ), ∀ (G : Type) [AddCommGroup G] [Fintype G] (N S T B : ℕ) [NeZero N],
  Admissible N S T B → 2 ≤ B →
    let R := Fintype.card G
    min 1 (spongeStb R N S T B / lg (4 * N ^ 2 * R)) / c ≤ (spongeGame G N B).advantage S T

/-! ## Inverting one of many images -/

/-- **With `D ≤ T` images the bound is about `(S + D) T / N`**, where the bound for one image would give only `D S T / N`. -/
def InversionBound : Prop := ∃ c : ℝ, ∀ (N M S T D : ℕ) [NeZero N] [NeZero M], Admissible N S T D →
  (inversionGame N M D).advantage S T ≤ c * lg (4 * N * M) ^ 5 * ((S + D) * T / min (M : ℝ) N)

/-- **That bound is attained for `M = N` and `√T ≤ D ≤ T`**, up to logarithms, by the better of two known attacks: exhaustive search,
and the time–memory–data attack of Biryukov and Shamir. -/
def InversionAttacksMatch : Prop := ∃ c > (0 : ℝ), ∀ (N S T D : ℕ) [NeZero N], Admissible N S T D → T ≤ D ^ 2 →
  min 1 ((S + D) * T / N / lg N) / c ≤ (inversionGame N N D).advantage S T

end ShortCollisions
