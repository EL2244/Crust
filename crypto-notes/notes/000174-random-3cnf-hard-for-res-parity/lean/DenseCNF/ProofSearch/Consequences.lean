import DenseCNF.Statements
import DenseCNF.ProofSearch.Writing
import Shared.Complexity.Circuit.CookLevin
import Shared.Complexity.Machines.Simulation
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.LinearAlgebra.GrowthTactic
/-!
# What Theorem 11.7 means for proof search

By the Cook–Levin theorem, the gap between linear and exponential size is NP-hard. So the least size of a refutation is
hard to approximate, and an algorithm that found short refutations quickly would decide every language in NP.
-/
namespace DenseCNF.Search
open ProofSystems Complexity Filter

/-- `Φ` is unsatisfiable. Its shortest refutation has linear size if `easy` holds, and exponential size otherwise. -/
structure Gap (C : ℕ) (Φ : CNF ℕ) (easy : Prop) : Prop where
  unsatisfiable : ¬Φ.Satisfiable
  short : easy → ∃ lines, Resolution.Refutation Φ lines ∧ lines.length ≤ C * Φ.size
  long : ¬easy → NeedsSize Φ.toLinear (2 ^ (Φ.size : ℝ) ^ (1 / 100 : ℝ))

/-- `F` with `k` more clauses that are always true. -/
def pad (F : CNF ℕ) (k : ℕ) : CNF ℕ := F ++ List.replicate k [(0, true), (0, false)]

theorem satisfiable_pad {F : CNF ℕ} {k : ℕ} : (pad F k).Satisfiable ↔ F.Satisfiable :=
  exists_congr fun x => by simp only [CNF.Holds, pad, List.forall_mem_append]; simp

/-- Every language in NP reduces to the gap. The formula can be made longer than the input, and than any given `N₀`. -/
theorem exists_gap_reduction (h : ProofSearch) {L : Lang} (hL : L ∈ NP) :
    ∃ (Φ : List Bool × ℕ → CNF ℕ) (C : ℕ), PolyTime Φ ∧
      ∀ x N₀, Gap C (Φ (x, N₀)) (x ∈ L) ∧ N₀ ≤ (Φ (x, N₀)).size ∧ codeLength (x, N₀) ≤ (Φ (x, N₀)).size := by
  obtain ⟨reduce, C, fast, spec⟩ := h
  obtain ⟨F, fastF, width, cook_levin⟩ := (mem_iff_pIn.1 hL).exists_cnf
  replace fastF := fastF.polyTime
  refine ⟨fun p => reduce (pad (F p.1) (codeLength p + p.2)), ⌈C⌉₊, by polytime, fun x N₀ => ?_⟩
  obtain ⟨longer, unsatisfiable, short, long⟩ := spec (pad (F x) (codeLength (x, N₀) + N₀))
    (List.forall_mem_append.2 ⟨fun C hC => (width x C hC).1.le, by simp⟩)
  rw [satisfiable_pad, ← cook_levin] at short long
  refine ⟨⟨unsatisfiable, fun hx => ?_, long⟩, ?_⟩
  · obtain ⟨lines, refutes, size⟩ := short hx
    grw [Nat.le_ceil C] at size
    exact ⟨lines, refutes, mod_cast size⟩
  · have : codeLength (x, N₀) + N₀ ≤ (pad (F x) (codeLength (x, N₀) + N₀)).size := by simp [pad, CNF.size]; omega
    have := this.trans (Nat.cast_le.1 longer)
    exact ⟨le_of_add_le_right this, le_of_add_le_left this⟩

theorem hardToApproximate_of (h : ProofSearch) : HardToApproximate := by
  refine ⟨1 / 200, by norm_num, fun L hL => ?_⟩
  obtain ⟨Φ, C, fast, spec⟩ := exists_gap_reduction h hL
  obtain ⟨N₀, wide⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (C * N : ℕ) * (2 : ℝ) ^ (N : ℝ) ^ (1 / 200 : ℝ) < 2 ^ (N : ℝ) ^ (1 / 100 : ℝ) := by growth
  refine ⟨fun x => (Φ (x, N₀), C * (Φ (x, N₀)).size), by polytime, fun x => ?_⟩
  obtain ⟨gap, large, -⟩ := spec x N₀
  refine ⟨gap.unsatisfiable, fun hx => ?_, fun hx lines refutes => (wide _ large).trans_le (gap.long hx lines refutes)⟩
  obtain ⟨resolution, refutes, size⟩ := gap.short hx
  obtain ⟨lines, refutes, same_size⟩ := refutes.toLinear
  exact ⟨lines, refutes, same_size.trans_le size⟩

/-- Run the machine for as long as a refutation of linear size would allow it. On the other side of the gap, it has no
time to write a refutation down. -/
theorem notAutomatable_of (h : ProofSearch) : NotAutomatable := by
  rintro ⟨M, c, finds⟩
  refine P_subset.antisymm fun L hL => mem_P_iff.2 ?_
  obtain ⟨Φ, C, fast, spec⟩ := exists_gap_reduction h hL
  let budget (p) := poly c (codeLength (Φ p) + bitsFor (Φ p) (C * (Φ p).size))
  have fast_budget : PolyTime budget := by unfold budget; polytime
  obtain ⟨d, polynomial⟩ := fast_budget.ptime.pbound
  obtain ⟨N₀, too_short⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, ((N + 1) ^ d : ℕ) < (2 : ℝ) ^ (N : ℝ) ^ (1 / 100 : ℝ) := by growth
  have decides (x) : x ∈ L ↔ (M.result (encode (Φ (x, N₀))) (budget (x, N₀))).isSome := by
    obtain ⟨gap, large, longer⟩ := spec x N₀
    simp only [Option.isSome_iff_exists, TuringMachine.result_eq_some]
    refine ⟨fun hx => ?_, fun ⟨y, halts⟩ => by_contra fun hx => ?_⟩
    · obtain ⟨resolution, refutes, size⟩ := gap.short hx
      obtain ⟨lines, refutes, bits⟩ := exists_few_bits refutes size
      obtain ⟨found, -, outputs⟩ := finds _ lines refutes
      exact ⟨_, outputs.mono (by unfold budget poly; grw [bits])⟩
    · obtain ⟨lines, refutes⟩ := ParityResolution.refutable_iff.2 gap.unsatisfiable
      obtain ⟨found, refutes, outputs⟩ := finds _ lines refutes
      obtain rfl := halts.unique outputs
      have written := calc
        found.length ≤ codeLength found := codeLength_eq found ▸ (length_lt_size_enc found).le
        _ ≤ budget (x, N₀) := halts.length_le
        _ ≤ ((Φ (x, N₀)).size + 1) ^ d := by grw [polynomial, ← codeLength_eq, longer]
      exact (too_short _ large).not_ge ((gap.long hx found refutes).trans (Nat.cast_le.2 written))
  rw [show L = {x | _} from Set.ext decides]
  clear_value budget
  polytime

end DenseCNF.Search
