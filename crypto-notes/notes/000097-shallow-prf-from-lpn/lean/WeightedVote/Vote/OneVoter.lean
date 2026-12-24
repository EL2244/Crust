import WeightedVote.Vote.Blurring
import Shared.Cryptography.Noise.Basic

/-!
# One voter becomes a coin

This is the heart of Theorem 3.3. Suppose that a voter affects the outputs only through the sum of its vote, with weight
2, and `T` fresh coins. Then the election can be run from LPN samples in place of the voter's secret. Uniform samples look
the same, and they are noisy copies of the votes of a coin.
-/

noncomputable section
namespace WeightedVote.Coins
open Complexity Cryptography

variable {N q T L s c : ℕ} {η ε δ : ℝ}

/-- `q` random inputs with their outputs. For the `i`-th input `x`, the vote `v i x` is added to `T` fresh coins, and
`rest i x` completes the election from that sum. -/
def amongCoins (T : ℕ) (rest : Fin q → Str N → ℤ → F2) (v : Fin q → Str N → F2) : Law (Fin q → Str N × F2) :=
  (unif (Fin q → Str N)).bind fun x => law fun (coins : Fin q → Str T) i =>
    (x i, rest i (x i) (tally (coins i) + 2 * sign (v i (x i))))

/-- The reduction. It is given inputs and labels, blurs every label by `K`, and completes the election. -/
def fromSamples (K : F2 → Law ℤ) (rest : Fin q → Str N → ℤ → F2) (p : (Fin q → Str N) × Str q) :
    Law (Fin q → Str N × F2) :=
  (Law.pi fun i => K (p.2 i)).map fun z i => (p.1 i, rest i (p.1 i) (z i))

/-- `q` random inputs, labelled with noisy copies of the votes `v`. -/
def noisyVotes (η : ℝ) (v : Fin q → Str N → F2) : Law ((Fin q → Str N) × Str q) :=
  (unif (Fin q → Str N)).bind fun x => (bernoulliBits (Fin q) η).map fun e => (x, fun i => v i (x i) + e i)

variable {K : F2 → Law ℤ} {rest : Fin q → Str N → ℤ → F2}

/-- LPN says that the noisy votes of a secret parity look like the noisy votes of a coin. -/
theorem noisyVotes_indist (hard : (lpn N q η).DecisionHard s ε) :
    ((unif (Str N)).bind fun σ => noisyVotes η fun (_ : Fin q) x => x ⬝ᵥ σ) ≈[s, ε]
      (unif (Str q)).bind fun coin => noisyVotes η fun i _ => coin i := by
  have parity : ((unif (Str N)).bind fun σ => noisyVotes η fun (_ : Fin q) x => x ⬝ᵥ σ) = (lpn N q η).sample :=
    Law.bind_comm ..
  have coin : ((unif (Str q)).bind fun coin => noisyVotes η fun i (_ : Str N) => coin i) = (unif _).prod (unif _) := by
    refine (Law.bind_comm ..).trans (congrArg _ (funext fun x => Law.ext' fun φ => (Law.ex_comm ..).trans ?_))
    exact (congrArg _ (funext fun e => ex_unif_comp (law_add_right e) fun b => φ (x, b))).trans (Law.ex_const ..)
  rw [parity, coin]
  exact hard

/-- Given noisy copies of any votes, the reduction practically runs the election with the true votes. -/
theorem close_fromSamples (blur : ∀ v, Close δ ((bernoulliBit η).bind fun e => K (v + e)) (votePlusCoins T v))
    (v : Fin q → Str N → F2) : Close (q * δ) ((noisyVotes η v).bind (fromSamples K rest)) (amongCoins T rest v) := by
  rw [noisyVotes, Law.bind_bind]
  refine Close.bind _ fun x => ?_
  have all := Close.pi fun i => blur (v i (x i))
  simp only [votePlusCoins] at all
  rw [Law.pi_bind, ← law_pi_eq_pi] at all
  exact (all.map fun z i => (x i, rest i (x i) (z i))).mono (by simp)

/-- The reduction is a small circuit. For every sample it holds one draw from each of the two laws `K y`, and selects
between them. -/
theorem indist_fromSamples {μ ν : Law ((Fin q → Str N) × Str q)} (h : μ ≈[s + q * c, ε] ν)
    (circ : ∀ i (z : F2 → ℤ), (∀ y, z y ∈ (K y).support) → HasCirc (fun p : Str N × F2 => rest i p.1 (z p.2)) c) :
    μ.bind (fromSamples K rest) ≈[s, ε] ν.bind (fromSamples K rest) := by
  let draws := (Law.pi K).iid (Fin q)
  have in_advance (μ : Law ((Fin q → Str N) × Str q)) :
      μ.bind (fromSamples K rest) = draws.bind fun z => μ.map fun p i => (p.1 i, rest i (p.1 i) (z i (p.2 i))) := by
    refine (congrArg _ (funext fun p => ?_)).trans (Law.bind_comm ..)
    have select := Law.pi_map (fun _ : Fin q => Law.pi K) fun i z => z (p.2 i)
    simp only [Law.pi_map_apply] at select
    rw [fromSamples, select]
    rfl
  rw [in_advance, in_advance]
  refine (Indist.bind_bad draws (bad := (· ∉ draws.support)) h.nonneg fun z hz => ?_).mono le_rfl ?_
  · have hz (i y) : z i y ∈ (K y).support := Law.mem_support_pi.1 (Law.mem_support_pi.1 (not_not.1 hz) i) y
    exact h.map (.pi_const fun i => ((IsProj.id.fst.hasCirc (s := 0)).prodMk (circ i (z i) (hz i))).comp_proj
      (f := fun p : (Fin q → Str N) × Str q => (p.1 i, p.2 i)) (by fun_prop)) (by simp)
  · rw [Law.pr_eq_zero_iff.2 fun _ => not_not.2, add_zero]

/-- **Among `T` coins of half its weight, a secret parity looks like one more coin.** -/
theorem voter_looks_like_coin (large : LargeLevels η L T) (hard : (lpn N q η).DecisionHard (s + q * c) ε)
    (circ : ∀ i (z : F2 → ℤ), (∀ y, |z y| ≤ T) → HasCirc (fun p : Str N × F2 => rest i p.1 (z p.2)) c) :
    ((unif (Str N)).bind fun σ => amongCoins T rest fun _ x => x ⬝ᵥ σ) ≈[s, ε + q / 2 ^ (L + 1)]
      (unif (Str q)).bind fun coin => amongCoins T rest fun i _ => coin i := by
  obtain ⟨K, small, blur⟩ := blurring η L T large
  have reduction := indist_fromSamples (K := K) (noisyVotes_indist hard) fun i z hz => circ i z fun y => small y _ (hz y)
  have parity := Close.bind (unif (Str N)) fun σ => close_fromSamples (rest := rest) blur fun _ x => x ⬝ᵥ σ
  have coin := Close.bind (unif (Str q)) fun coin => close_fromSamples (rest := rest) blur fun i _ => coin i
  exact ((parity.symm.indist.trans reduction).trans coin.indist).mono le_rfl (le_of_eq (by field_simp; ring))

end WeightedVote.Coins
