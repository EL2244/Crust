import NumberPartitioning.Statements
import NumberPartitioning.WorstCase.Algorithm
import NumberPartitioning.WorstCase.SmallRelations
import NumberPartitioning.Background.Lattices.FindingRelations
import NumberPartitioning.Scheme.Basic
import NumberPartitioning.WorstCase.Circuit
import Shared.LinearAlgebra.GrowthTactic

/-!
# Worst-case hardness is enough (Section 6)

A solver that finds relations with coefficients 0 and ±1 among uniform residues can be used to find them in any list that is
much longer. Sums of the given residues need not be uniform, but at some scale their number grows slowly. Hashing allows the
solver to remove the entropy that is present at that scale, and differencing removes the rest.

Each of the paper's six steps has a file in `WorstCase/`: `Scale`, `Hashing`, `SmallRelations`, `Coordinates`, `Differencing`
and `ValidCoefficients`. The algorithm is in `OneRun` and `Algorithm`. Unlike the paper's, it reads only a short prefix of
the list. This makes `d` smaller, and in return it is enough to know that its work is polynomial in the length of that
prefix.
-/

namespace NumberPartitioning
open Complexity Cryptography Filter Finset WorstCase

namespace WorstCase
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m N₀ q : ℕ} [Fact q.Prime] (Z : Sizes m N₀) {find : Z.Finder q}
  {S : Solver q (Fin N₀) 1}

/-- **Steps 1 to 6.** On every list of `n ^ 5` residues, a run with the right guess succeeds with probability `1 / D⁴`. -/
theorem one_run_succeeds (upper : q ≤ 2 ^ m) (lower : 2 ^ m ≤ 2 * q) (long : Z.n ^ 5 ≤ Fintype.card ι)
    (finds : FindsRelations Z.D find) (often : 0.95 ≤ successRate S) (A : ι → ZMod q) :
    ∃ guess, 1 / (Z.D ^ 4 : ℕ) ≤ (Z.run find S A guess).pr (IsRelation A) := by
  have D_pos := Z.D_pos
  have unit : Z.D ^ 3 < q := by have := Z.invertible; omega
  have short : Fintype.card (Fin Z.r × Fin N₀) ≤ Z.D := by simpa using Z.short
  obtain ⟨reliable, never_zero⟩ := repeated_is_reliable often Z.r_pos
  -- 1. At some scale `u`, the number of likely sums grows slowly.
  obtain ⟨i, hi, slow⟩ := exists_scale_of_slow_growth A (m := m) (E := Z.D ^ 8) (Γ := Z.D ^ (Z.r - 7)) Z.s_pos
    (by positivity) (by positivity) (by rwa [ZMod.card]) (by exact_mod_cast Z.growth)
  have u_pos : 0 < (Z.D ^ 8) ^ i := by positivity
  have u_lt : (Z.D ^ 8) ^ i < Z.n := (Nat.pow_lt_pow_right (Nat.one_lt_pow (by norm_num) Z.one_lt_D) hi).trans_le Z.scales
  generalize (Z.D ^ 8) ^ i = u at slow u_pos u_lt
  -- 2. With offsets of the right width `ω`, half of all `ρ` make the combined elements small in two ways.
  obtain ⟨ω, ω_lt, confined⟩ := hashing_confines _ slow reliable short Z.m_pos Z.r_large Z.D_large
    ((Nat.le_self_pow three_ne_zero _).trans unit.le) upper
  let μ (ρ : Str m) := combined (repeated Z.r S) (signedSums A u) ω (num ρ)
  have often_confined : 1 / 4 ≤ (unif (Str m)).pr fun ρ => IsConfined (μ ρ) Z.D Z.r := by
    linarith [confined.trans (pr_unif_le_two_mul_pr_coins upper lower _)]
  -- 3. Then `r` of them are likely to have a small relation, and lattice reduction finds one.
  have found : 1 / 8 ≤ (unif (Str m)).ex fun ρ => ((μ ρ).iid (Fin Z.r)).pr fun y => IsRelation y (find y) := by
    have := often_confined.trans ((Law.pr_mono _ fun ρ h => small_relation_is_found h finds).trans
      (Law.pr_ge_le _ (fun _ => Law.pr_nonneg _ _) one_half_pos))
    linarith
  -- 4. So for some place `j` and coefficient `h`, many further elements get coordinates.
  obtain ⟨j, h, nonzero, many⟩ := many_have_coordinates find (by norm_num) Z.n_pos (8 ^ Z.L) found
  -- 5. Differencing makes the coordinates zero, which gives a relation among these elements.
  have relation (y) (enough : 8 ^ Z.L ≤ #(usable find j h y)) : IsRelation (fun o => y (.inr o)) (Z.signs find j h y) :=
    have ⟨used, support, vanishes⟩ := differencing_finds_signs (coordinates find j y) Z.entries Z.clears enough
    ⟨used, combination_eq_zero_of_coordinates nonzero unit support vanishes⟩
  -- 6. Its coefficients on the list are valid, unless an index was drawn twice.
  have valid := le_pr_oneRun (m := m) (ω := ω) A u_pos never_zero relation
  exact ⟨(⟨u, u_lt⟩, ⟨ω, ω_lt⟩, j, h), (Z.success u_lt.le short long).trans ((sub_le_sub_right many _).trans valid)⟩

/-- Results are verified, so the algorithm almost always succeeds. -/
theorem algorithm_succeeds (upper : q ≤ 2 ^ m) (lower : 2 ^ m ≤ 2 * q) (long : Z.n ^ 5 ≤ Fintype.card ι)
    (finds : FindsRelations Z.D find) (often : 0.95 ≤ successRate S) (A : ι → ZMod q) :
    1 - 1 / 2 ^ m ≤ (Z.algorithm find S A).pr (IsRelation A) :=
  have ⟨_, succeeds⟩ := one_run_succeeds Z upper lower long finds often A
  le_pr_firstRelation m (pow_pos Z.D_pos 4) succeeds

end WorstCase

/-- **Theorem 6.1.** Run the algorithm on a prefix of the list, with block reduction to find the small relations. -/
theorem random_lists_suffice : RandomListsSuffice := by
  intro block_reduction c
  obtain ⟨e, small_circuit⟩ := algorithm_is_a_small_circuit
  obtain ⟨d, ε, d_pos, ε_pos, sizes⟩ := exists_sizes c (e := 5 * (e + 1)) (by omega)
  obtain ⟨k, finder⟩ := finding_small_relations block_reduction ε_pos
  obtain ⟨r₀, finder⟩ := eventually_atTop.1 finder
  refine ⟨d, 0, d_pos, fun φ φ_pos => ?_⟩
  filter_upwards [sizes k r₀, (by growth : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ φ)] with N sizes rare m N₀ q m_ge m_le short
  simp only [pow_zero, mul_one]
  obtain ⟨Z, budget, quality, dimension, cost⟩ := sizes m N₀ m_ge m_le short
  have fits {i : ℕ} (le : i ≤ 5 * (e + 1)) : Z.n ^ i ≤ N := (Nat.pow_le_pow_right Z.n_pos le).trans budget
  -- Block reduction loses a factor `2 ^ (ε r) = D`, and takes fewer than `n` gates.
  obtain ⟨find, gates, good⟩ := finder Z.r dimension m q (Z.D ^ 3) q.lt.le (by have := Z.invertible; omega)
  have root : √Z.r ≤ Z.D := Real.sqrt_le_iff.2
    ⟨Z.D.cast_nonneg, by exact_mod_cast le_trans (by have := Z.r_le; omega) (Nat.le_self_pow two_ne_zero Z.D)⟩
  have finds : FindsRelations Z.D find := fun y z h => good _ y z h <|
    calc 2 ^ (ε * Z.r) * (√Z.r * Z.D) ≤ Z.D * (Z.D * Z.D) := by rw [quality]; gcongr
      _ = (Z.D ^ 3 : ℕ) := by push_cast; ring
  -- The algorithm reads the first `n ^ 5` entries.
  have length : Z.n ^ 5 = 2 ^ (20 * Z.L) := by rw [Z.n_eq]; ring
  let place (i : Str (20 * Z.L)) : Fin N := ⟨num i, (num_lt i).trans_le (length ▸ fits (by omega))⟩
  obtain ⟨T, calls, ⟨s₁, s₂, size, circuits⟩, run⟩ := small_circuit m N₀ q N Z find place q.lt.le (gates.mono cost)
  refine ⟨T, ?_, ⟨s₁, s₂, size.trans (fits (by omega)), circuits⟩, fun S often A => ?_⟩
  · exact le_fifth_root ((Nat.pow_le_pow_left calls 5).trans (by rw [← pow_mul]; exact fits (by omega)))
  · rw [run, Law.pr_map]
    calc 1 - φ ≤ 1 - 1 / 2 ^ m := sub_le_sub_left ((inv_two_pow_le (fits (i := 0) (by omega)) Z.m_pos m_ge).trans rare) 1
      _ ≤ _ := algorithm_succeeds Z q.lt.le q.le_two_mul (by simp [length]) finds often fun i => A (place i)
      _ ≤ _ := Law.pr_mono _ fun x => isRelation_extend fun _ _ same => num_injective (Fin.mk.inj same)

end NumberPartitioning
