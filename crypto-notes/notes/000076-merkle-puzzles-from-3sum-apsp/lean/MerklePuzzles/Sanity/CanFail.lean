import MerklePuzzles.Sanity.CanCompute
import MerklePuzzles.Theorems.Introduction
import Shared.Complexity.WordRAM.Fast.Step

/-!
# The definitions of security can fail

Each part of Definition 8.3 rejects a protocol that is broken. Merkle's own protocol works, and has no security exponent
of 2 or more. A protocol that sends nothing hides its bit and does not work. The identity is not a one-way function. And
what a party writes is short enough for Eve to read.
-/

noncomputable section
namespace MerklePuzzles
open Filter Set

section
variable {First Secret Second : ℕ → Type} [∀ N, Written (First N)] [∀ N, Written (Second N)]
  {protocol : ∀ N, Protocol (First N) (Secret N) (Second N)} {S ε : ℕ → ℝ} {τ : ℝ}

/-- Under an assumption that is known to be true, a broken protocol fails both parts of `SecureUnder`. -/
theorem BrokenAt.fails_both_parts (broken : BrokenAt id protocol S) (c : ℕ) (hard : τ < 1)
    (small : ∀ᶠ N in atTop, ε N ≤ 1 / 4) :
    (¬ ∀ᶠ N : ℕ in atTop, (¬ ∃ A, InSize A ((N : ℝ) ^ τ) ∧ (threeSum c N).SolvedBy A) →
      ∀ eve, InSize eve (S N) → (protocol N).advantage eve < ε N) ∧
    ¬ ∀ eve, InTime id eve S → ∃ A : ∀ N, (threeSum c N).Input → Law (threeSum c N).Output,
      InTime id A (fun N => (N : ℝ) ^ τ) ∧
        ∀ᶠ N in atTop, ε N ≤ (protocol N).advantage (eve N) → (threeSum c N).SolvedBy (A N) := by
  obtain ⟨eve, ⟨time, size⟩, wins⟩ := broken
  obtain ⟨circuits, programs⟩ := threeSum_hard_below_one c hard
  have often : ∀ᶠ N in atTop, ε N ≤ (protocol N).advantage (eve N) := by
    filter_upwards [wins 1, small, @eventually_mul_rpow_le .polynomial _ _ 4 (show (-1 : ℝ) < 0 by norm_num)]
    intro N (wins : 1 / 2 - (N : ℝ) ^ (-1 : ℝ) ≤ _) small (rare : 4 * (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (0 : ℝ))
    rw [Real.rpow_zero] at rare
    linarith
  refine ⟨fun secure => ?_, fun secure => ?_⟩
  · obtain ⟨N, ⟨secure, hard⟩, size, often⟩ := ((secure.and circuits).and (size.and often)).exists
    exact (secure hard _ size).not_ge often
  · obtain ⟨A, fast, solves⟩ := secure eve time
    obtain ⟨N, ⟨solves, fails⟩, often⟩ := ((solves.and (programs A fast)).and often).exists
    exact fails (solves often)

end

/-- Merkle's protocol works at the cost `M = N ^ μ`, and yet it has no security exponent of 2 or more. -/
theorem merkle_works_without_gap {σ : ℚ} {τ μ E : ℝ} (pos : 0 < σ) (lt : σ < 1) (cost : σ < μ) (two : 2 ≤ E)
    (hard : τ < 1) : ∃ protocol, Implements id protocol (sumProtocol σ) ∧ Works id protocol (fun N => (N : ℝ) ^ μ) ∧
      ¬ HasGap id protocol (range threeSum) τ μ E := by
  let _ := Scale.polynomial
  have positive : (0 : ℝ) < σ := by exact_mod_cast pos
  obtain ⟨-, protocol, implements, works, -⟩ :=
    merkle_from_sums σ (3 + 3 * σ + μ) μ 1 pos lt cost le_rfl (by linarith) (by linarith)
  refine ⟨protocol, implements, works, fun ⟨_, x, hx, secure⟩ => ?_⟩
  have broken := ((exhaustive_search σ (μ * E) pos).1 (by nlinarith)).2.of_implements implements
  have secure := secure _ ⟨0, rfl⟩
  simp only [← Real.rpow_mul (Nat.cast_nonneg _)] at secure
  refine (broken.fails_both_parts 0 hard ?_).2 secure.programs
  filter_upwards [eventually_mul_rpow_le 4 (show μ * -x < 0 by nlinarith)]
  intro N (rare : 4 * (N : ℝ) ^ (μ * -x) ≤ (N : ℝ) ^ (0 : ℝ))
  rw [Real.rpow_zero] at rare
  show (N : ℝ) ^ (μ * -x) ≤ 1 / 4
  linarith

/-- Nothing is sent, and Bob tosses a coin. -/
def silent : Protocol Unit Unit Unit where
  alice := .pure ((), ())
  bob _ := law fun b : Bool => ((), b)
  aliceBit _ := false

/-- No eavesdropper has any advantage against it, -/
theorem silent_advantage (eve : Unit × Unit → Law Bool) : silent.advantage eve = 0 := by
  have total := (eve ((), ())).pr_not (· = true)
  simp only [Bool.not_eq_true] at total
  show (unif Bool).ex (fun b => (eve ((), ())).pr (· = b)) - 1 / 2 = 0
  rw [ex_unif, Fintype.sum_bool, total, Fintype.card_bool]
  ring

/-- and it does not work: the parties disagree half of the time. -/
theorem silent_fails {μ : ℝ} (pos : 0 < μ) : ¬ Works id (fun _ => silent) fun N => (N : ℝ) ^ μ := by
  intro works
  have half : silent.error = 1 / 2 := by
    show (unif Bool).pr (false ≠ ·) = 1 / 2
    simpa using pr_unif_eq true
  obtain ⟨N, small, large⟩ := ((works.error 1).and (@eventually_le_rpow .polynomial _ 4 pos)).exists
  have large : (4 : ℝ) ≤ (N : ℝ) ^ μ := large
  rw [half, Real.rpow_neg_one] at small
  linarith [inv_anti₀ (by norm_num) large]

/-- The identity is inverted with certainty at nearly linear cost, so it is not secure under a true assumption. -/
theorem identity_not_oneWay (c : ℕ) {τ e : ℝ} (hard : τ < 1) (lt : 1 < e) :
    ¬ SecureUnder id (threeSum c) (fun N => (N : ℝ) ^ τ) (fun N => inversion fun x : BitString (N + 1) => x)
      (fun N => (N : ℝ) ^ e) fun _ => 1 := by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  have := Grows.length
  have fast : Fast 1 fun N (x : BitString (N + 1)) => x := .of_local
  have explicit := fast.realized.explicit .written .written lt
  intro secure
  obtain ⟨N, secure, hard, size⟩ := (secure.circuits.and ((threeSum_hard_below_one c hard).1.and explicit.2)).exists
  refine (secure hard _ size).ne ?_
  classical
  simp [inversion, Law.pr_pure]

/-! ## Outputs are short -/

/-- A program prints one bit in a step, so its time bounds the length of its output. -/
theorem InTime.length_le {n : ℕ → ℕ} {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)]
    {A : ∀ N, X N → Law (Y N)} {T : ℕ → ℝ} (h : InTime n A T) :
    ∀ᶠ N in atTop, Nonempty (X N) → Written.length (Y N) ≤ ⌊T N⌋₊ := by
  obtain ⟨machine, h⟩ := h
  filter_upwards [h] with N h ⟨x⟩
  have short := congrArg (Law.pr · fun y => y.length ≤ ⌊T N⌋₊) (h x).2
  rw [Complexity.WordRAM.Program.outputLaw, pr_law, Law.pr_eq_one _ fun _ => machine.program.length_output_le ..,
    Law.pr_map] at short
  by_contra long
  rw [Law.pr_eq_zero _ fun y => by simpa [cells] using long] at short
  exact one_ne_zero short

/-- In a protocol that works at the cost `M`, each message has at most `M` bits. -/
theorem Works.messages_short {n : ℕ → ℕ} {First Secret Second : ℕ → Type} [∀ N, Written (First N)]
    [∀ N, Written (Secret N)] [∀ N, Written (Second N)] {protocol : ∀ N, Protocol (First N) (Secret N) (Second N)}
    {M : ℕ → ℝ} (h : Works n protocol M) :
    ∀ᶠ N in atTop, Written.length (First N) ≤ ⌊M N⌋₊ ∧ Written.length (Second N) ≤ ⌊M N⌋₊ := by
  filter_upwards [h.alice.1.length_le, h.bob.1.length_le] with N alice bob
  obtain ⟨ι, _, p, x, -, total, -⟩ := (protocol N).alice.isAverage
  have : Nonempty ι := by
    by_contra empty
    rw [not_nonempty_iff] at empty
    simp at total
  exact ⟨(Nat.le_add_right ..).trans (alice ⟨()⟩), (Nat.le_add_right ..).trans (bob ⟨(x (Classical.arbitrary ι)).1⟩)⟩

end MerklePuzzles
