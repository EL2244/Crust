import Nechiporuk.Constructions.EveryFunction
import Nechiporuk.Constructions.SpanPrograms

/-!
# The least sizes

A program bounds the least size from above, and the least size is that of some program.
-/

namespace Nechiporuk

variable {ι K : Type} [Field K] {f : BooleanFunction ι} {G : Network ι}

theorem RS_le (h : ∀ x, G.Accepts x ↔ f x) : RS f ≤ G.size := Nat.sInf_le ⟨G, h, rfl⟩

theorem NBP_le (hG : G.Acyclic) (h : ∀ x, G.Accepts x ↔ f x) : NBP f ≤ G.size := Nat.sInf_le ⟨G, hG, h, rfl⟩

theorem ParityBP_le (hG : G.Acyclic) (h : ∀ x, Odd (G.pathCount x) ↔ f x) : ParityBP f ≤ G.size :=
  Nat.sInf_le ⟨G, hG, h, rfl⟩

theorem AP_le (P : ArithmeticProgram K ι) (h : ∀ x, P.value x ≠ 0 ↔ f x) : AP K f ≤ P.size := Nat.sInf_le ⟨P, h, rfl⟩

theorem SP_le (P : SpanProgram K ι) (h : ∀ x, P.Accepts x ↔ f x) : SP K f ≤ P.size := Nat.sInf_le ⟨P, h, rfl⟩

/-! A network with exactly `f x` accepting paths computes `f` in every sense. -/

section Unambiguous

open Classical

theorem Network.accepts_iff_of_unambiguous {x : ι → Bool} (acyclic : (G.subgraph x).Acyclic)
    (count : G.pathCount x = if f x then 1 else 0) : G.Accepts x ↔ f x := by
  simp [accepts_iff_pathCount_ne_zero acyclic, count]

theorem Network.odd_iff_of_unambiguous {x : ι → Bool} (count : G.pathCount x = if f x then 1 else 0) :
    Odd (G.pathCount x) ↔ f x := by
  by_cases h : f x <;> simp [count, h]

theorem Network.value_ne_zero_iff_of_unambiguous {x : ι → Bool} (hG : G.Acyclic)
    (count : G.pathCount x = if f x then 1 else 0) : (G.toArithmetic hG K).value x ≠ 0 ↔ f x := by
  simp [value_toArithmetic, count]

end Unambiguous

variable [Fintype ι] (K f)

theorem exists_size_eq_RS : ∃ G : Network ι, (∀ x, G.Accepts x ↔ f x) ∧ G.size = RS f :=
  have ⟨G, hG, count⟩ := exists_program f
  Nat.sInf_mem (s := {s | ∃ G : Network ι, (∀ x, G.Accepts x ↔ f x) ∧ G.size = s})
    ⟨_, G, fun x => G.accepts_iff_of_unambiguous (G.acyclic_subgraph hG x) (count x), rfl⟩

theorem exists_size_eq_NBP : ∃ G : Network ι, G.Acyclic ∧ (∀ x, G.Accepts x ↔ f x) ∧ G.size = NBP f :=
  have ⟨G, hG, count⟩ := exists_program f
  Nat.sInf_mem (s := {s | ∃ G : Network ι, G.Acyclic ∧ (∀ x, G.Accepts x ↔ f x) ∧ G.size = s})
    ⟨_, G, hG, fun x => G.accepts_iff_of_unambiguous (G.acyclic_subgraph hG x) (count x), rfl⟩

theorem exists_size_eq_ParityBP :
    ∃ G : Network ι, G.Acyclic ∧ (∀ x, Odd (G.pathCount x) ↔ f x) ∧ G.size = ParityBP f :=
  have ⟨G, hG, count⟩ := exists_program f
  Nat.sInf_mem (s := {s | ∃ G : Network ι, G.Acyclic ∧ (∀ x, Odd (G.pathCount x) ↔ f x) ∧ G.size = s})
    ⟨_, G, hG, fun x => G.odd_iff_of_unambiguous (count x), rfl⟩

theorem exists_size_eq_AP : ∃ P : ArithmeticProgram K ι, (∀ x, P.value x ≠ 0 ↔ f x) ∧ P.size = AP K f :=
  have ⟨G, hG, count⟩ := exists_program f
  Nat.sInf_mem (s := {s | ∃ P : ArithmeticProgram K ι, (∀ x, P.value x ≠ 0 ↔ f x) ∧ P.size = s})
    ⟨_, G.toArithmetic hG K, fun x => G.value_ne_zero_iff_of_unambiguous hG (count x), rfl⟩

theorem exists_size_eq_SP : ∃ P : SpanProgram K ι, (∀ x, P.Accepts x ↔ f x) ∧ P.size = SP K f :=
  have ⟨G, hG, count⟩ := exists_program f
  have ⟨P, computes, _⟩ := G.exists_spanProgram K (G.acyclic_subgraph hG) count
  Nat.sInf_mem (s := {s | ∃ P : SpanProgram K ι, (∀ x, P.Accepts x ↔ f x) ∧ P.size = s}) ⟨_, P, computes, rfl⟩

theorem RS_le_NBP : RS f ≤ NBP f :=
  have ⟨_, _, computes, size⟩ := exists_size_eq_NBP f
  size ▸ RS_le computes

variable {K f}

theorem le_AP {c : ℝ} (h : ∀ P : ArithmeticProgram K ι, (∀ x, P.value x ≠ 0 ↔ f x) → c ≤ P.size) : c ≤ AP K f :=
  have ⟨P, computes, size⟩ := exists_size_eq_AP K f
  size ▸ h P computes

theorem le_NBP {c : ℝ} (h : ∀ G : Network ι, G.Acyclic → (∀ x, G.Accepts x ↔ f x) → c ≤ G.size) : c ≤ NBP f :=
  have ⟨G, hG, computes, size⟩ := exists_size_eq_NBP f
  size ▸ h G hG computes

end Nechiporuk
