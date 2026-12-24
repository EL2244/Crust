import RandomFrege.Main
import RandomFrege.Tests.Depth
import Shared.ProofSystems.Frege.SimulatesResolution
import Shared.ProofSystems.Frege.Shoenfield
/-!
# Tests of the definitions

The CNFs of both theorems do have refutations of constant depth. Without (Overlap), or at constant width, there are
short ones.
-/
namespace RandomFrege
open Finset Filter Topology Real ProofSystems ProofSystems.Frege ProofSystems.RandomCNF

/-- Three clauses of width 2 that share the variable 0, and no other. -/
theorem three_clauses : let Φ : CNF ℕ := [[(0, true), (1, true)], [(0, true), (2, false)], [(3, true), (0, false)]]
    Width Φ 2 ∧ ¬ Width Φ 3 ∧ Overlap Φ 1 ∧ ¬ Overlap Φ 0 ∧ Degree Φ 3 ∧ ¬ Degree Φ 2 := by
  refine ⟨by unfold Width; decide, by unfold Width; decide, by unfold Overlap; decide, by unfold Overlap; decide,
    fun v => ?_, fun h => ?_⟩
  · exact_mod_cast (card_filter_le ..).trans (List.toFinset_card_le _)
  · exact absurd (show _ ≤ 2 by exact_mod_cast h 0) (by decide)

/-- The other tests are about complete Frege systems, and Shoenfield's is one. -/
theorem exists_complete_system : ∃ F : System, F.Complete [.const false, .const true, .not, .and, .or, .imp] :=
  ⟨_, shoenfield_complete (by decide) (by decide)⟩

/-- A complete system refutes every unsatisfiable CNF in constant depth. -/
theorem exists_refutation {F : System} {basis : List Connective} (complete : F.Complete basis)
    (zero : .const false ∈ basis) :
    ∃ d, ∀ n (Φ : CNF (Fin n)), ¬ Φ.Satisfiable → ∃ lines, RefutesInDepth F d (overNat Φ) lines := by
  obtain ⟨d, refutes⟩ := complete.refutes zero
  refine ⟨d, fun n Φ unsatisfiable => ?_⟩
  obtain ⟨lines, refutation, shallow⟩ := refutes (Φ := overNat Φ) fun ⟨x, holds⟩ =>
    unsatisfiable ⟨(x ·), fun C hC => by
    obtain ⟨_, mem, isTrue⟩ := holds _ (List.mem_map_of_mem hC)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 mem
    exact ⟨l, hl, isTrue⟩⟩
  exact ⟨lines, refutation, fun A hA => A.alternations_le_depth.trans (shallow A hA).2⟩

/-- So Theorem 1.1 is about refutations that exist: with probability `1 - o(1)`, the random CNF has one. -/
theorem random_CNFs_have_refutations {F : System} {basis : List Connective} (complete : F.Complete basis)
    (zero : .const false ∈ basis) : ∃ d, ∀ k m : ℕ → ℕ, (∀ᶠ n in atTop, k n ≤ n ∧ 2 ^ k n * n ≤ m n) →
      Tendsto (fun n => prob n (k n) (m n) fun Φ => ∃ lines, RefutesInDepth F d (overNat Φ) lines) atTop (𝓝 1) :=
  let ⟨d, refutes⟩ := exists_refutation complete zero
  ⟨d, fun _ _ h => tendsto_one_mono (tendsto_unsatisfiable h) (.of_forall fun n _ => refutes n _)⟩

theorem hypotheses_can_be_met : HypothesesCanBeMet := by
  intro F basis complete zero
  obtain ⟨d, refutes⟩ := exists_refutation complete zero
  obtain ⟨hk, hm⟩ := example_in_range
  obtain ⟨q, likely⟩ := sparse_likely hk.isBigO hm
  refine ⟨1 + 3, d, q, ?_⟩
  filter_upwards [likely.eventually (lt_mem_nhds one_pos)] with n pos
  obtain ⟨ω, sparse⟩ := not_forall.1 fun none => pos.ne' (prob_eq_zero none)
  obtain ⟨unsatisfiable, overlap, degree⟩ := not_not.1 sparse
  exact ⟨_, card_vars_overNat _, width_sample ω, overlap, degree, refutes n _ unsatisfiable⟩

/-- The clause `C`, extended in all `2ᵏ` ways by literals on the variables below `k`. -/
def extensions : ℕ → Clause ℕ → CNF ℕ
  | 0, C => [C]
  | k + 1, C => extensions k ((k, true) :: C) ++ extensions k ((k, false) :: C)

theorem length_extensions (k : ℕ) (C : Clause ℕ) : (extensions k C).length = 2 ^ k := by
  induction k generalizing C <;> simp [extensions, pow_succ, mul_two, *]

theorem vars_extensions {k : ℕ} {C D : Clause ℕ} (h : D ∈ extensions k C) :
    D.map Prod.fst = List.range k ++ C.map Prod.fst := by
  induction k generalizing C with
  | zero => rw [List.mem_singleton.1 h]; rfl
  | succ k ih => obtain h | h := List.mem_append.1 h <;> simp [ih h, List.range_succ]

/-- Resolution derives a clause from its extensions in a tree. -/
theorem derive_from_extensions {Φ : CNF ℕ} {w : ℕ} (k : ℕ) (C : Clause ℕ) (sub : extensions k C ⊆ Φ)
    (narrow : C.length + k ≤ w) :
    ∃ lines : CNF ℕ, Derivation (Resolution.Infers Φ) lines ∧ C ∈ lines ∧ lines.WidthAtMost w ∧
      lines.length < 2 * 2 ^ k := by
  induction k generalizing C with
  | zero =>
    exact ⟨[C], .cons .nil (.clause (sub List.mem_cons_self) (List.Subset.refl _)) (by simp), by simp,
      by simpa [CNF.WidthAtMost], by simp⟩
  | succ k ih =>
    obtain ⟨sub₁, sub₀⟩ := List.append_subset.1 sub
    obtain ⟨l₁, derivation₁, mem₁, width₁, length₁⟩ := ih _ sub₁ (by rw [List.length_cons]; omega)
    obtain ⟨l₀, derivation₀, mem₀, width₀, length₀⟩ := ih _ sub₀ (by rw [List.length_cons]; omega)
    exact ⟨C :: (l₁ ++ l₀), (derivation₁.append derivation₀).cons (.resolve k (List.Subset.refl _) (List.Subset.refl _))
      (by simp [mem₁, mem₀]), by simp, List.forall_mem_cons.2 ⟨by omega, List.forall_mem_append.2 ⟨width₁, width₀⟩⟩,
      by rw [List.length_cons, List.length_append]; omega⟩

/-- The example is the CNF of all `2ᵏ` clauses on the same `k` variables. -/
theorem overlap_is_needed : OverlapIsNeeded := by
  intro F basis complete zero
  obtain ⟨c, simulates⟩ := complete.simulates_resolution zero
  refine ⟨5, c, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * c)] with n large
  have patterns : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  generalize Nat.log 2 n = k at patterns
  have narrow : k + 1 ≤ n := Nat.lt_two_pow_self.trans_le patterns
  have vars (C) (h : C ∈ extensions k []) : C.vars = range k := by ext; simp [Clause.vars, vars_extensions h]
  obtain ⟨tree, derivation, ends, width, length⟩ := derive_from_extensions (w := k) k [] (List.Subset.refl _) (by simp)
  obtain ⟨lines, refutation, size, shallow⟩ := simulates ⟨derivation, ends⟩ width
  refine ⟨extensions k [], ?_, fun C hC => ?_, fun v => ?_, lines,
    ⟨refutation, fun A hA => A.alternations_le_depth.trans (shallow A hA).2⟩, size.trans ?_⟩
  · exact (card_le_card fun v hv => let ⟨C, hC, mem⟩ := CNF.mem_vars.1 hv; vars C hC ▸ mem).trans
      ((card_range k).trans_le (by omega))
  · exact ⟨by simpa using congrArg List.length (vars_extensions hC), by rw [vars C hC, card_range]⟩
  · exact_mod_cast (card_filter_le ..).trans ((List.toFinset_card_le _).trans (length_extensions k []).le)
  · calc _ ≤ c * n ^ 3 * (2 * n) := by gcongr; omega
      _ = 2 * c * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ large.le
      _ = n ^ 5 := by ring

/-- Theorem 1.2 fails at every large constant width, with the same `q` for all of them: the CNF stays fixed as `n` grows. -/
theorem width_is_needed {F : System} {basis : List Connective} (complete : F.Complete basis)
    (zero : .const false ∈ basis) : ∃ c d q : ℕ, ∀ᶠ k in atTop, ∀ᶠ n : ℕ in atTop, ∃ Φ : CNF ℕ, #Φ.vars ≤ n ∧ Width Φ k ∧
      Overlap Φ q ∧ Degree Φ (2 ^ k * logb 2 n ^ c) ∧ ∃ lines, RefutesInDepth F d Φ lines ∧ proofSize lines ≤ n := by
  obtain ⟨c, d, q, met⟩ := hypotheses_can_be_met F basis complete zero
  refine ⟨c, d, q, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually met]
    with k ⟨Φ, vars, width, overlap, degree, lines, refutes⟩
  rw [Nat.log_pow one_lt_two] at width degree
  filter_upwards [eventually_ge_atTop (2 ^ k), eventually_ge_atTop (proofSize lines)] with n large long
  refine ⟨Φ, vars.trans large, width, overlap, fun v => (degree v).trans ?_, lines, refutes, long⟩
  gcongr
  exact one_lt_two

end RandomFrege
