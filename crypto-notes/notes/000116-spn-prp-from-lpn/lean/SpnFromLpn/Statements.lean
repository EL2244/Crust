import SpnFromLpn.Definitions

/-!
# What is proved

Attackers are Boolean circuits. Theorem 1.1 names three notions from the shared library.

* `StrongPRP E S ε` says that no circuit of size `S`, with oracle gates for encryption and decryption, tells `E` from a
  uniform permutation with advantage above `ε`. The key of `E` is uniform, so the round keys are independent.
* `Polynomially` asks for such a claim with `S = N ^ c` and `ε = 1 / S`, for every `c` and all large `N`.
* `DecisionLPN Polynomially η` says that, in the same sense, no circuit tells up to `S` samples `(x, ⟨x, σ⟩ + e)` from
  uniform ones. The secret `σ` and each `x` are uniform strings of `N` bits, and each `e` is 1 with probability `η N`.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Filter

/-- **Theorem 1.1.** There are a constant `C₀` and explicit bit permutations such that, if LPN is polynomially hard at
some rate `η ≤ 1 / (lg N) ^ C₀`, then the network with the Toffoli S-box and any polynomial number `R ≥ n²` of rounds is a
strong pseudorandom permutation. -/
def Main : Prop :=
  ∃ (C₀ : ℕ) (b : ℕ → ℕ) (L : ∀ N, Wiring (b N)), Explicit L ∧
    ∀ η, LowNoise C₀ η → DecisionLPN Polynomially η →
      ∀ R, EnoughRounds b R → Polynomially fun N => StrongPRP (spn toffoli (L N) (R N))

/-- **Theorem 9.19.** Stronger forms of LPN give the same cipher more security. At a rate `η ≤ N ^ (-β)`,
quasi-polynomial hardness gives quasi-polynomial security, and sub-exponential hardness gives `2 ^ (c √(lg n))` bits of
security. -/
def MoreSecurity : Prop :=
  ∃ (C₀ : ℕ) (b : ℕ → ℕ) (L : ∀ N, Wiring (b N)), Explicit L ∧
    ∀ η R, EnoughRounds b R →
      let secure := fun N => StrongPRP (spn toffoli (L N) (R N))
      (LowNoise C₀ η → DecisionLPN Polynomially η → Polynomially secure) ∧
      ∀ β : ℝ, 0 < β → (∀ᶠ N : ℕ in atTop, η N ≤ (N : ℝ) ^ (-β)) →
        (DecisionLPN Quasipolynomially η → Quasipolynomially secure) ∧
        (DecisionLPN Subexponentially η →
          ∃ c : ℝ, 0 < c ∧ AtSize (fun N => 2 ^ ⌊(2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (4 * b N)))⌋₊) secure)

/-- **Section 2.** If LPN is hard at a low noise rate, then after polylogarithmically many shuffles and secret cuts the
final order of the deck looks like an unrelated shuffle. This holds for any polynomial number of decks under one secret,
with all the shuffles and vectors in full view. -/
def DecksLookShuffled : Prop :=
  ∃ C₀ c : ℕ, ∀ η, LowNoise C₀ η → DecisionLPN Polynomially η →
    Polynomially fun N S => WeaklyPseudorandom (finalOrder N (Nat.log 2 N ^ c)) S S

/-- **Theorem 7.1.** In a finite perfect group, however its elements are written, `m = t ^ c` shuffles and cuts make a
weak pseudorandom function with an error of `2 ^ (1 - t)` for each input. Each input uses `M₀` samples of LPN at the rate
`1 / (2 M₀)`. No assumption is needed if the key is longer than the total number of samples by `t` bits. -/
def ShuffleAndCutIsWeakPRF : Prop :=
  ∀ (Γ ρ : Type) [Group Γ] [Finite Γ] [Bits Γ] [Finite ρ] (τ : (ρ → F2) → Γ), IsCut τ →
    ∃ c C : ℕ, ∀ t N q S : ℕ, 2 ≤ t → 1 ≤ N →
      let M₀ := (Nat.card ρ + 1) * t ^ c
      (∀ η ε : ℝ, η ≤ 1 / (2 * M₀) → (lpn N (q * M₀) η).DecisionHard (S + q * (t * N) ^ C) ε →
        WeaklyPseudorandom (shuffleAndCut τ N (t ^ c)) q S (ε + 2 * q / 2 ^ t)) ∧
      (q * M₀ + t ≤ N → WeaklyPseudorandom (shuffleAndCut τ N (t ^ c)) q S (1 / 2 ^ t + 2 * q / 2 ^ t))

end SpnFromLpn
