import QuantumOracleQueries.Fakes.Fakeable
import QuantumOracleQueries.Simulation.PrefixSearch
import Shared.Cryptography.Efficient

/-!
# Eve on a classical computer

If `PromiseBQP ⊆ PromiseBPP`, a classical Eve can estimate the probabilities of the attack's runs on fakes, although she may be
unable to sample from them. That is enough for her strategy, as in the paper's proof of Theorem 6.1(b). She finds a heavy position
by searching through prefixes, and she says yes with nearly the probability that the attack does on a fake.
-/

noncomputable section
namespace QuantumOracleQueries
open Finset Complexity Cryptography PrefixSearch

/-- A classical computer finds a heavy outcome of a quantum computer, outside a given set, from tests of prefixes. -/
theorem QApprox.exists_classical_search (collapse : PromiseBQP ⊆ PromiseBPP) {α : Type} {e : α → Tree} {n N : α → ℕ}
    {π : ∀ a, Law (BitString (n a))} {read : ∀ a, Finset (BitString (n a))} (hπ : QApprox e π) (hn : PTime e n)
    (hread : PTime e read) (hN : PTime e N) :
    ∃ choice : ∀ a, Law (BitString (n a)), PSample e choice ∧
      ∀ a, 0 < N a → FindsHeavy (1 / N a) (fun i => if i ∈ read a then 0 else (π a).mass i) (choice a) := by
  -- The weight of a prefix is the probability of a bit that the quantum computer samples.
  have hasPrefix : QApprox (ext e fun a => Fin (n a + 1) × BitString (n a)) fun p =>
      (π p.1).map fun i => decide (firstBits p.2.1 i = p.2.2 ∧ i ∉ read p.1) :=
    (hπ.pull _ ptree_ext).map (by unfold firstBits; ptime)
  have weight (a : α) (l : ℕ) (x : BitString (n a)) :
      ((π a).map fun i => decide (firstBits l i = x ∧ i ∉ read a)).pr (· = true) =
        prefixWeight (fun i => if i ∈ read a then 0 else (π a).mass i) l x := by
    simp only [Law.pr_map, decide_eq_true_eq]
    simp only [Law.pr_eq_sum, prefixWeight, sum_filter, ite_and, ite_not]
  -- It is compared with `3β / 4` and `β`. All prefixes are tested with the same coins.
  obtain ⟨test, htest, decides⟩ := hasPrefix.exists_threshold_test collapse (q := fun p => 4 * N p.1)
    (t := fun p => 2 * n p.1 + 3) (.const 3) (by ptime) (by ptime)
  obtain ⟨coins, answer, hcoins, hanswer, same⟩ := PSample.common (f := fun a p => test ⟨a, p⟩) htest (by ptime)
  refine ⟨fun a => law fun r : Str (coins a) => search (fun l x => answer a (⟨min l (n a), by omega⟩, x) r) (2 * N a),
    .law (by ptime) (ptime_search (by ptime) (by ptime) (by ptime)), fun a pos => ?_⟩
  refine findsHeavy_search (law fun r l x => answer a (⟨min l (n a), by omega⟩, x) r) pos (fun i => ?_) ?_ fun l hl x => ?_
  · split_ifs; exacts [le_rfl, Law.mass_nonneg _ _]
  · exact (sum_le_sum fun i _ => by split_ifs; exacts [Law.mass_nonneg _ _, le_rfl]).trans (π a).sum_mass.le
  · have pos' : (0 : ℝ) < N a := Nat.cast_pos.2 pos
    have correct := decides ⟨a, ⟨min l (n a), by omega⟩, x⟩ (Nat.mul_pos four_pos pos)
    rw [same, weight, show ((3 : ℕ) + 1) / (4 * N a : ℕ) = (1 / N a : ℝ) by push_cast; field_simp; ring] at correct
    simpa only [min_eq_left hl, Nat.cast_mul, Nat.cast_ofNat, law_map] using correct

variable {α : Type} [Coded α] {n m E k : α → ℕ} {A : ∀ a, Attack (BitString (n a)) (BitString (m a)) Bool}

/-- **If `PromiseBQP ⊆ PromiseBPP`, Eve's strategy can be followed in probabilistic polynomial time.** -/
theorem Fakeable.exists_classical_eve (hA : Fakeable A) (collapse : PromiseBQP ⊆ PromiseBPP) (hE : PTime enc E)
    (hk : PTime enc k) : ∃ B, InProbabilisticPolyTime B ∧ ∀ a, 1 ≤ E a → 1 ≤ k a → IsEve (A a) (E a) (k a) (B a) := by
  obtain ⟨hn, hm, hT, run, look⟩ := hA
  have threshold : PTime enc fun a => inverseThreshold (A a).queries (E a) (k a) := by unfold inverseThreshold; ptime
  obtain ⟨next, hnext, finds⟩ := look.exists_classical_search collapse (read := fun p => dom p.2) hn.weaken
    (by unfold dom; ptime) threshold.weaken
  obtain ⟨output, houtput, close⟩ := run.exists_classical_bit collapse (D := fun p => 8 * E p.1) (by ptime)
  refine ⟨fun a => ⟨k a * (4 * inverseThreshold (A a).queries (E a) (k a)), fun ρ => next ⟨a, ρ⟩, fun ρ => output ⟨a, ρ⟩⟩,
    ⟨PTime.polyTime (by dsimp only; ptime), ppt_iff.2 hnext, ppt_iff.2 houtput⟩,
    fun a hE hk => ⟨rfl, fun ρ => finds ⟨a, ρ⟩ (inverseThreshold_pos (A a).queries_pos hE hk), fun ρ => (close ⟨a, ρ⟩).mono ?_⟩⟩
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

end QuantumOracleQueries
