import QuantumOracleQueries.Fakes.Fakeable
import QuantumOracleQueries.Rare.Eve
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# Eve on a quantum computer

This is the Eve of Section 2. To choose a query, she runs the attack on many fakes, sees where it looks, and reads the unread
position that came up most often. At the end she runs it on one last fake and outputs its answer.

The paper's proof of Theorem 6.1(b) searches through prefixes instead. That is needed only on a classical computer.
-/

noncomputable section
namespace QuantumOracleQueries
open Finset Complexity

/-! ## The most frequent position is nearly the heaviest -/

section
variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- How often `i` occurs in a sample. -/
def occurrences (sample : Fin N → X) (i : X) : ℕ := #{j | sample j = i}

/-- The same, except that the positions in `read` do not count. -/
def votes (read : Finset X) (sample : Fin N → X) (i : X) : ℕ := if i ∈ read then 0 else occurrences sample i

/-- The Euclidean distance between the frequencies in a sample and the true probabilities. -/
def samplingError (π : Law X) (sample : Fin N → X) : ℝ := √(∑ i, (occurrences sample i / N - π.mass i) ^ 2)

/-- That distance is about `1 / √N`, however many positions there are. -/
theorem ex_samplingError_le (π : Law X) (hN : 0 < N) : (π.iid (Fin N)).ex (samplingError π) ≤ √(1 / N) := by
  have positive : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have each (i : X) : ((π.iid (Fin N)).ex fun sample => (occurrences sample i / N - π.mass i) ^ 2) ≤ π.mass i / N := by
    have variance := Law.variance_pi_sum (fun _ : Fin N => π) univ fun _ x => if x = i then 1 else 0
    rw [Law.variance, Law.ex_pi_sum _ _ fun _ x => if x = i then 1 else 0] at variance
    simp only [Law.variance_indicator, ← Law.pr_eq, ← Law.mass_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_boole] at variance
    calc _ = ((π.iid (Fin N)).ex fun sample => (occurrences sample i - N * π.mass i) ^ 2) / N ^ 2 := by
          rw [← Law.ex_div_const]; exact Law.ex_congr _ fun _ => by field_simp
      _ = π.mass i / N * (1 - π.mass i) := (congrArg (· / _) variance).trans (by field_simp)
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg (π.mass_nonneg i) positive.le) (sub_le_self _ (π.mass_nonneg i))
  refine (Law.jensen_sqrt _ fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans (Real.sqrt_le_sqrt ?_)
  rw [Law.ex_sum, ← π.sum_mass, sum_div]
  exact sum_le_sum fun i _ => each i

/-- The position with the most votes is as heavy as any other, up to twice the sampling error. -/
theorem Attack.weight_le_of_votes {Y Out : Type} [Fintype Y] [Nonempty Y] (A : Attack X Y Out) (ρ : List (X × Y))
    (sample : Fin N → X) {i winner : X} (most : votes (dom ρ) sample i ≤ votes (dom ρ) sample winner) :
    A.weight ρ i ≤ A.weight ρ winner + 2 * samplingError (A.fakeLook ρ) sample := by
  have near (i : X) : |votes (dom ρ) sample i / N - A.weight ρ i| ≤ samplingError (A.fakeLook ρ) sample := by
    unfold votes Attack.weight
    split_ifs
    · simp [samplingError]
    · exact Real.abs_le_sqrt (single_le_sum (f := fun i => ((occurrences sample i : ℝ) / N - (A.fakeLook ρ).mass i) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
  have share : (votes (dom ρ) sample i / N : ℝ) ≤ votes (dom ρ) sample winner / N := by gcongr
  linarith [(abs_le.1 (near i)).1, (abs_le.1 (near winner)).2]

end

/-! ## The algorithm -/

variable {α Out : Type} [Coded Out] {n m E k : α → ℕ}

/-- The position with the most votes can be found in polynomial time, because it occurs in the sample. -/
theorem exists_most_votes {e : α → Tree} {N : α → ℕ} {read : ∀ a, Finset (BitString (n a))}
    {sample : ∀ a, Fin (N a + 1) → BitString (n a)} (hread : PTime e read) (hsample : PTime e sample) :
    ∃ winner, PTime e winner ∧ ∀ a i, votes (read a) (sample a) i ≤ votes (read a) (sample a) (winner a) := by
  have listed := hsample.listed
  obtain ⟨j, hj, best⟩ := listed.exists_argmax (f := fun a j => votes (read a) (sample a) (sample a j))
    (by unfold votes occurrences; ptime)
  refine ⟨fun a => sample a (j a), by ptime, fun a i => ?_⟩
  by_cases occurs : ∃ j, sample a j = i
  · obtain ⟨j, rfl⟩ := occurs
    exact best a j
  · rw [show votes (read a) (sample a) i = 0 by simp_all [votes, occurrences]]
    exact Nat.zero_le _

variable [Coded α] {A : ∀ a, Attack (BitString (n a)) (BitString (m a)) Out}

/-- **Finding a heavy position.** For the threshold `β = 1 / D`, about `64 / β²` runs on fakes are enough. -/
theorem Fakeable.exists_sampled_choice (hA : Fakeable A) {D : α → ℕ} (hD : PTime enc D) :
    ∃ next : ∀ p : Σ a, List (BitString (n a) × BitString (m a)), Law (BitString (n p.1)), QSample (ext enc _) next ∧
      ∀ a ρ, 0 < D a → FindsHeavy (1 / D a) ((A a).weight ρ) (next ⟨a, ρ⟩) := by
  have samples := hA.look.iid (ι := fun p => Fin ((8 * D p.1) ^ 2 + 1)) (by ptime)
  obtain ⟨winner, hwinner, most⟩ := exists_most_votes
    (e := ext (ext enc fun a => List (BitString (n a) × BitString (m a))) fun p => Fin ((8 * D p.1) ^ 2 + 1) → BitString (n p.1))
    (read := fun p => dom p.1.2) (by unfold dom; ptime) .var
  have elected := samples.map (Y := fun p => BitString (n p.1)) (f := fun p sample => winner ⟨p, sample⟩) hwinner
  obtain ⟨next, hnext, close⟩ := elected.exists_sample (D := fun p => 4 * D p.1) (by ptime)
  refine ⟨next, hnext, fun a ρ positive ⟨i, heavy⟩ => ?_⟩
  replace positive : (0 : ℝ) < D a := Nat.cast_pos.2 positive
  have ideal := Law.const_le_ex (((A a).fakeLook ρ).iid (Fin ((8 * D a) ^ 2 + 1))) fun sample =>
    (A a).weight_le_of_votes ρ sample (most ⟨⟨a, ρ⟩, sample⟩ i)
  have sampling : (((A a).fakeLook ρ).iid (Fin ((8 * D a) ^ 2 + 1))).ex (samplingError ((A a).fakeLook ρ)) ≤ 1 / D a / 8 := by
    refine (ex_samplingError_le _ (Nat.succ_pos _)).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [div_div, div_pow, one_pow, mul_comm _ 8]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have rounding := (abs_le.1 (((close ⟨a, ρ⟩).mono (δ := 1 / D a / 4) (by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))).abs_ex_sub_le
    ((A a).weight_nonneg ρ) ((A a).weight_le_one ρ))).1
  rw [Law.ex_add, Law.ex_const_mul] at ideal
  rw [Law.ex_map] at rounding
  dsimp only at ideal rounding
  linarith

/-- **A quantum computer can follow Eve's strategy** in polynomial time. -/
theorem Fakeable.exists_quantum_eve (hA : Fakeable A) (hE : PTime enc E) (hk : PTime enc k) :
    ∃ B, InQuantumPolyTime B ∧ ∀ a, 1 ≤ E a → 1 ≤ k a → IsEve (A a) (E a) (k a) (B a) := by
  have ⟨hn, hm, hT, _, _⟩ := hA
  have threshold : PTime enc fun a => inverseThreshold (A a).queries (E a) (k a) := by unfold inverseThreshold; ptime
  obtain ⟨next, hnext, finds⟩ := hA.exists_sampled_choice threshold
  obtain ⟨output, houtput, close⟩ := hA.run.exists_sample (D := fun p => 8 * E p.1) (by ptime)
  refine ⟨fun a => ⟨k a * (4 * inverseThreshold (A a).queries (E a) (k a)), fun ρ => next ⟨a, ρ⟩, fun ρ => output ⟨a, ρ⟩⟩,
    ⟨PTime.polyTime (by dsimp only; ptime), qSample_iff.1 hnext, qSample_iff.1 houtput⟩,
    fun a hE hk => ⟨rfl, fun ρ => finds a ρ (inverseThreshold_pos (A a).queries_pos hE hk), fun ρ => (close ⟨a, ρ⟩).mono ?_⟩⟩
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

end QuantumOracleQueries
