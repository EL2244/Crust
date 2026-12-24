import WeightedVote.Definitions.Vote
import WeightedVote.Definitions.Security
import WeightedVote.Definitions.ExplicitCircuits
import WeightedVote.Definitions.Trees

/-!
# Shallow pseudorandom functions from LPN, by a weighted vote

The statements of the paper. They are proved in `WeightedVote.Main`.

Depth is always measured in the key and the input together, which is the meaning of `uncurry`. Numbers are written in
unary, so `PolyTime k` says that `k N` is at most polynomial in `N` and can be computed in polynomial time.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Function

/-! An explicit circuit names an input bit by its position: the side of a pair and the index in a table at which it
stands. -/

local instance codedBit : Coded (Idx F2) := inferInstanceAs (Coded Unit)
local instance codedSide {X Y : Type} [Bits X] [Bits Y] [Coded (Idx X)] [Coded (Idx Y)] : Coded (Idx (X × Y)) :=
  inferInstanceAs (Coded (Idx X ⊕ Idx Y))
local instance codedIndex {ι : Type} [Finite ι] [Coded ι] {δ : ι → Type} [∀ i, Bits (δ i)] [∀ i, Coded (Idx (δ i))] :
    Coded (Idx (∀ i, δ i)) := inferInstanceAs (Coded (Σ i, Idx (δ i)))

/-! ## The main theorem -/

/-- **Theorem 1.1.** Suppose that LPN is hard for circuits of polynomial size at a noise rate of at most `1/2 - 1/poly`.
Then (a) a weighted vote with polynomially many voters is a weak PRF in `TC⁰`, and (b) there is a PRF in `NC¹`. -/
def MainTheorem : Prop :=
  ∀ (d : ℕ) (η : ℕ → ℝ), BelowHalf d η → DecisionLPN Polynomially η →
    (∃ R T : ℕ → ℕ, PolyTime R ∧ PolyTime T ∧ ExplicitTC0 (fun N => uncurry (vote N (R N) (T N))) ∧
      IsWeakPRF Polynomially fun N => vote N (R N) (T N)) ∧
    ∃ (k : ℕ → ℕ) (F : ∀ N, Str (k N) → Str N → F2), PolyTime k ∧ ExplicitNC1 (fun N => uncurry (F N)) ∧
      IsPRF Polynomially F

/-! ## Security of the weighted vote -/

/-- The part of condition (3.1) that concerns the size `T` of a level. The noise rate is `η`, and `L` sets the
statistical error. -/
structure LargeLevels (η : ℝ) (L T : ℕ) : Prop where
  rate_nonneg : 0 ≤ η
  rate_lt : η < 1 / 2
  one_le : 1 ≤ L
  odd : Odd T
  large : 8 * (L + 3) / (1 - 2 * η) ^ 2 ≤ T

/-- **Theorem 3.3.** The reduction at one length: `q` random inputs with their outputs look like a uniform string. -/
def ConcreteSecurity : Prop :=
  ∀ (N q R T L s : ℕ) (η ε : ℝ), LargeLevels η L T → L + Real.logb 2 T ≤ R →
    (lpn N q η).DecisionHard (s + 168 * q * R * T * (N + R)) ε →
      Pseudorandom ((law (vote N R T)).bind (examples q)) s (R * T * (ε + q / 2 ^ L))

/-- The example after Theorem 3.3. At the noise rate `1/4`, 161 levels of 4833 voters bring the statistical error down to
`2 ^ (-128)` for each input. -/
def NumericalExample : Prop :=
  ∀ (N q s : ℕ) (ε : ℝ), (lpn N q (1 / 4)).DecisionHard (s + 2 ^ 27 * q * (N + 161)) ε →
    Pseudorandom ((law (vote N 161 4833)).bind (examples q)) s (2 ^ 20 * ε + q / 2 ^ 128)

/-- **Lemma 3.4.** A noisy copy `v + e` of a vote can be blurred until it has practically the distribution of the true
vote, with weight 2, plus `T` coins. -/
def Blurring : Prop :=
  ∀ (η : ℝ) (L T : ℕ), LargeLevels η L T → ∃ K : F2 → Law ℤ, (∀ y, ∀ z ∈ (K y).support, |z| ≤ T) ∧
    ∀ v, Close (1 / 2 ^ (L + 2)) ((bernoulliBit η).bind fun e => K (v + e))
      (law fun coins : Str T => tally coins + 2 * sign v)

/-- The size of a level in Theorem 3.5. -/
def levelSize (d N : ℕ) : ℕ := 2 * (N + 3) * N ^ (2 * d) + 1

/-- The number of levels in Theorem 3.5. -/
def levels (d N : ℕ) : ℕ := N + Nat.clog 2 (levelSize d N)

/-- **Theorem 3.5.** One family of weighted votes, in `TC⁰` and in `NC¹`, is as secure as LPN is hard. -/
def WeakFunction : Prop :=
  ∀ d : ℕ, let f N := vote N (levels d N) (levelSize d N)
    ExplicitTC0 (fun N => uncurry (f N)) ∧ ExplicitNC1 (fun N => uncurry (f N)) ∧
      ∀ η, BelowHalf d η → ∀ L ∈ [Polynomially, QuasiPolynomially, Subexponentially], DecisionLPN L η → IsWeakPRF L f

/-- **Corollary 3.6.** For polynomial security at a constant noise rate, `O(lg⁴ N)` voters suffice, and then their votes
can be counted in `AC⁰`. So the weak PRF is an `AC⁰` function of a secret linear map. -/
def FewVoters : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < 1 / 2 → ∃ (R T : ℕ → ℕ) (C : ℕ), PolyTime R ∧ PolyTime T ∧
    (∀ N ≥ 2, R N * T N ≤ C * N.log2 ^ 4) ∧ ExplicitAC0 (fun N (v : Fin (R N) → Str (T N)) => winner v) ∧
    (DecisionLPN Polynomially (fun _ => η) → IsWeakPRF Polynomially fun N => vote N (R N) (T N))

/-! ## Chosen inputs -/

/-- **Section 4.** The trees turn any weak PRF in `NC¹` into a full one in `NC¹`. -/
def WeakToFull : Prop :=
  ∀ (k : ℕ → ℕ) (f : ∀ N, Str (k N) → Str N → F2), PolyTime k → ExplicitNC1 (fun N => uncurry (f N)) →
    ExplicitNC1 (fun N => uncurry (forest f N)) ∧
      ∀ L ∈ [Polynomially, QuasiPolynomially], IsWeakPRF L f → IsPRF L (forest f)

/-- **Section 4.** The trees over the weighted votes of Theorem 3.5, with their keys laid out as strings, are the full
function. -/
def ForestOfVotes : Prop :=
  ∀ d : ℕ, ∃ (k : ℕ → ℕ) (f : ∀ N, Str (k N) → Str N → F2),
    (∀ N, law (f N) = law (vote N (levels d N) (levelSize d N))) ∧ PolyTime k ∧
      ExplicitNC1 (fun N => uncurry (forest f N)) ∧
        ∀ η, BelowHalf d η → ∀ L ∈ [Polynomially, QuasiPolynomially], DecisionLPN L η → IsPRF L (forest f)

/-- **Corollary 4.1.** One family of functions in `NC¹` is a polynomially or quasi-polynomially secure PRF, if LPN is that
hard. -/
def FullFunction : Prop :=
  ∀ d : ℕ, ∃ (k : ℕ → ℕ) (F : ∀ N, Str (k N) → Str N → F2), PolyTime k ∧ ExplicitNC1 (fun N => uncurry (F N)) ∧
    ∀ η, BelowHalf d η → ∀ L ∈ [Polynomially, QuasiPolynomially], DecisionLPN L η → IsPRF L F

/-! ## What the two functions do not give -/

/-- **Section 3.4.** The inputs must be random: no family of weighted votes is a full PRF. -/
def VoteNotFull : Prop := ∀ R T : ℕ → ℕ, ¬IsPRF Polynomially fun N => vote N (R N) (T N)

/-- **Section 3.4.** The result leans toward each voter of the top level: it goes that voter's way with probability
`1/2 + Θ(1/√T)`. -/
def TopLevelLeans : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (N R T : ℕ) (t : Fin T) (x : Str N), x ≠ 0 →
    ((unif _).pr fun σ => vote N (R + 1) T σ x = 1 ↔ sign (x ⬝ᵥ σ (Fin.last R) t) = 1) - 1 / 2 ∈
      Set.Icc (c / √T) (1 / √T)

/-- **Section 3.4.** With chosen inputs, a circuit of polynomial size therefore writes down a list that contains all
secrets of the top level, for almost every key. -/
def TopLevelExposed : Prop :=
  ∃ c : ℕ, ∀ N R T : ℕ, ∃ list : (Str N → F2) → Fin ((N + T + 2) ^ c) → Str N,
    HasOracleCirc (fun O (_ : Unit) => list O) ((N + T + 2) ^ c) ∧
      ((unif _).pr fun σ => ∃ t, σ (Fin.last R) t ∉ Set.range (list (vote N (R + 1) T σ))) ≤ c * T ^ 2 / 2 ^ N

/-- **Section 3.4.** The levels must be large: a circuit of size `N ^ O(T)` breaks the vote on random inputs. -/
def SmallLevelsBroken : Prop :=
  ∃ c : ℕ, ∀ N R T : ℕ, 0 < T → ∃ q ≤ (N + 2) ^ (c * T),
    ¬Pseudorandom ((law (vote N (R + 1) T)).bind (examples q)) ((N + 2) ^ (c * T)) (1 / 2)

/-- **End of Section 4.** The full function is not sub-exponentially secure, whatever it is built from. -/
def ForestNotSubexponential : Prop :=
  ∀ (k : ℕ → ℕ) (f : ∀ N, Str (k N) → Str N → F2), ¬IsPRF Subexponentially (forest f)

end WeightedVote
