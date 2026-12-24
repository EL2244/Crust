import StatisticalDifference.Definitions
import Shared.Complexity.Classes.Oracle
import Shared.Cryptography.Ideal.Simulation
import Shared.Cryptography.ZeroKnowledge.Circuits

/-!
# Oracle machines are black boxes

Suppose that an oracle is built from a pair of functions, so that each of its answers depends on one value of the pair. A machine
that runs in polynomial time with this oracle makes polynomially many queries to the pair, and has an output of polynomial
length. Once its output is padded with zeros, it is a black box in the sense of Definition 7.1.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {X Y Q A : Type} {m q q' : ℕ}

/-- A machine makes one query in each round. -/
theorem hasQueries_run (M : OracleAlgorithm X Q A Y) (x : X) : HasQueries (M.run · x) (M.rounds x) := by
  have answers (k : ℕ) : HasQueries (M.answers · x k) k := by
    induction k with
    | zero => exact .const []
    | succ k ih => exact ih.bind fun l => (HasQueries.query (M.query x l)).map (l ++ [·])
  exact (answers _).map (M.output x)

variable [Coded Y]

/-- One randomized algorithm draws from `μ C`, for every pair `C`, with at most `q` queries and at most `q` bits of output. -/
def DrawnWithQueries (μ : FunctionPair m → Law Y) (q : ℕ) : Prop :=
  ∃ F : Law (FunctionPair m → Y), (∀ f ∈ F.support, HasQueries f q ∧ ∀ C, codeLength (f C) ≤ q) ∧ ∀ C, μ C = F.map (· C)

/-- A machine that runs in polynomial time on a random input of length at most `n` draws its output with `poly(n)` queries. -/
theorem drawnWithQueries_of_isPolyTime [Coded X] [Coded Q] [Coded A] [Finite A] {M : OracleAlgorithm X Q A Y}
    (h : M.IsPolyTime) : ∃ c : ℕ, ∀ {m n : ℕ} (O : FunctionPair m → Q → A) (input : Law X), (∀ z, HasQueries (O · z) 1) →
      (∀ x ∈ input.support, codeLength x ≤ n) → DrawnWithQueries (fun C => input.map (M.run (O C))) ((n + 1) ^ c) := by
  have self : PTime (fun p : X × (Q → A) => enc p.1) fun p => p.1 := PTree.self
  obtain ⟨c, bound⟩ := (h.rounds.ptime.pull _ self).pbound.add (h.oTime (O := Prod.snd) self).size
  refine ⟨c, fun {m n} O input one short => ⟨input.map fun x C => M.run (O C) x, fun f mem => ?_, fun _ => rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 mem
  have small (C : FunctionPair m) : M.rounds x + codeLength (M.run (O C) x) ≤ (n + 1) ^ c := by
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.succ_le_succ (short x hx)) c)
    simpa only [codeLength_eq] using bound (x, O C)
  exact ⟨((hasQueries_run M x).comp one).mono (by have := small Prod.snd; omega), fun C => (Nat.le_add_left ..).trans (small C)⟩

namespace DrawnWithQueries
variable {μ ν : FunctionPair m → Law Y} {α β ε : ℝ}

theorem mono (h : DrawnWithQueries μ q) (le : q ≤ q') : DrawnWithQueries μ q' :=
  let ⟨F, few, eq⟩ := h
  ⟨F, fun f mem => ⟨(few f mem).1.mono le, fun C => ((few f mem).2 C).trans le⟩, eq⟩

theorem codeLength_le (h : DrawnWithQueries μ q) (C : FunctionPair m) (y : Y) (mem : y ∈ (μ C).support) : codeLength y ≤ q := by
  obtain ⟨F, few, eq⟩ := h
  obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 (eq C ▸ mem)
  exact (few f hf).2 C

/-- The black box writes the code of the outcome, padded with zeros. -/
theorem exists_blackBox (h : DrawnWithQueries μ q) : ∃ B : BlackBox m q q, ∀ C, B.output C = (μ C).map (paddedCode q) := by
  obtain ⟨F, few, eq⟩ := h
  have algorithm (f : FunctionPair m → Y) : ∃ A : QueryAlg (F2 × Str m) (Str m) (Str q),
      A.AtMost q ∧ (f ∈ F.support → ∀ C, A.run C = paddedCode q (f C)) := by
    by_cases mem : f ∈ F.support
    · obtain ⟨A, budget, run⟩ := (few f mem).1.map (paddedCode q)
      exact ⟨A, budget, fun _ => run⟩
    · exact ⟨.ret 0, QueryAlg.atMost_ret _, (absurd · mem)⟩
  choose A budget run using algorithm
  refine ⟨⟨F.map A, fun _ mem C => ?_⟩, fun C => ?_⟩
  · obtain ⟨f, -, rfl⟩ := Law.mem_support_map.1 mem
    exact (budget f).length_le C
  · rw [eq, BlackBox.output, Law.map_map, Law.map_map]
    exact F.map_congr_support fun f mem => run f mem C

/-- Padding keeps entropies, so the outcomes of a black-box reduction may be of any type. -/
theorem hasBlackBoxReduction (hμ : DrawnWithQueries μ q) (hν : DrawnWithQueries ν q)
    (h : ∀ C : FunctionPair m, (α ≤ C.distance → 1 ≤ (μ C).entropy - (ν C).entropy) ∧
      (C.distance ≤ β → (μ C).entropy - (ν C).entropy ≤ -1)) : HasBlackBoxReduction α β m q q := by
  have same {μ : FunctionPair m → Law Y} (h : DrawnWithQueries μ q) (C : FunctionPair m) :
      ((μ C).map (paddedCode q)).entropy = (μ C).entropy :=
    (μ C).entropy_map_of_injOn fun y hy y' hy' => paddedCode_inj (h.codeLength_le C y hy) (h.codeLength_le C y' hy')
  obtain ⟨B₀, eq₀⟩ := hμ.exists_blackBox
  obtain ⟨B₁, eq₁⟩ := hν.exists_blackBox
  exact ⟨B₀, B₁, by simpa only [eq₀, eq₁, same hμ, same hν] using h⟩

/-- It also keeps distances, so the same goes for a black-box polarization. -/
theorem hasBlackBoxPolarization (hμ : DrawnWithQueries μ q) (hν : DrawnWithQueries ν q)
    (h : ∀ C : FunctionPair m, (α ≤ C.distance → 1 - ε ≤ statDist (μ C) (ν C)) ∧ (C.distance ≤ β → statDist (μ C) (ν C) ≤ ε)) :
    HasBlackBoxPolarization α β ε m q q := by
  have same (C : FunctionPair m) : statDist ((μ C).map (paddedCode q)) ((ν C).map (paddedCode q)) = statDist (μ C) (ν C) :=
    statDist_map_of_injective_on (hμ.codeLength_le C) (hν.codeLength_le C) fun _ _ => paddedCode_inj
  obtain ⟨B₀, eq₀⟩ := hμ.exists_blackBox
  obtain ⟨B₁, eq₁⟩ := hν.exists_blackBox
  exact ⟨B₀, B₁, by simpa only [eq₀, eq₁, same] using h⟩

end DrawnWithQueries
end StatisticalDifference
