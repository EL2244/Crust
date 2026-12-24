import Shared.Cryptography.Indist

/-! # A small circuit reads few entries of a table -/

namespace OwnKey
open Complexity Cryptography

variable {X Y : Type} {S : ℕ} {ε : ℝ}

/-- The output of a circuit of size S depends on at most 2S + 1 input bits. -/
theorem exists_bits_read [Bits X] {D : X → F2} (small : HasCirc D S) :
    ∃ A : Finset (Idx X), A.card ≤ 2 * S + 1 ∧ ∀ x y, (∀ i ∈ A, bit i x = bit i y) → D x = D y := by
  classical
  obtain ⟨s, le, W, circuit, output⟩ := hasCirc_F2.1 small
  -- The gates read a set A of input bits, and a wire may itself be one more input bit.
  suffices ∃ A : Finset (Idx X), A.card ≤ 2 * s ∧ ∀ w ∈ W, ∃ B : Finset (Idx X), B.card ≤ 1 ∧
      ∀ x y, (∀ i ∈ A ∪ B, bit i x = bit i y) → w x = w y by
    obtain ⟨A, few, wires⟩ := this
    obtain ⟨B, one, reads⟩ := wires D output
    exact ⟨A ∪ B, (A.card_union_le B).trans (by omega), reads⟩
  clear le output
  induction circuit with
  | start =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨{i}, le_rfl, by simp⟩, ⟨∅, by simp⟩]
  | gate op _ left right ih =>
    obtain ⟨A, few, wires⟩ := ih
    obtain ⟨B₁, one₁, reads₁⟩ := wires _ left
    obtain ⟨B₂, one₂, reads₂⟩ := wires _ right
    refine ⟨A ∪ B₁ ∪ B₂, by linarith [A.card_union_le B₁, (A ∪ B₁).card_union_le B₂], ?_⟩
    rintro w (rfl | old)
    · exact ⟨∅, by simp, fun x y same => congrArg₂ op (reads₁ x y fun i _ => same i (by grind))
        (reads₂ x y fun i _ => same i (by grind))⟩
    · obtain ⟨B, one, reads⟩ := wires w old
      exact ⟨B, one, fun x y same => reads x y fun i _ => same i (by grind)⟩

/-- Two random tables are indistinguishable if they are so on every small set of positions. -/
theorem indist_of_entries [Finite X] [Bits Y] {μ ν : Law (X → Y)}
    (h : ∀ A : Finset X, A.card ≤ 2 * S + 1 → (μ.map fun f (x : A) => f x) ≈[S, ε] ν.map fun f (x : A) => f x) :
    μ ≈[S, ε] ν := fun D small => by
  classical
  obtain ⟨B, few, reads⟩ := exists_bits_read small
  obtain ⟨f₀⟩ := μ.nonempty
  let A : Finset X := B.image fun i => i.1
  let fill : (A → Y) → X → Y := Function.updateFinset f₀ A
  have same (f : X → Y) : D (fill fun x => f x) = D f :=
    reads _ _ fun i read => congrArg (bit i.2) (dite_eq_left (Finset.mem_image_of_mem _ read))
  have free : IsProj fill := by unfold fill Function.updateFinset; fun_prop
  simpa only [Law.pr_map, same] using h A (Finset.card_image_le.trans few) _ (small.comp_proj free)

end OwnKey
