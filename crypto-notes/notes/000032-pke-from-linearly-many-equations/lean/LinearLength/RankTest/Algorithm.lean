import LinearLength.Background.Computed
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Gaussian elimination computes the corank

The products of all the multipliers with the bits of a word are spanned by the products of a few generators with those
bits. So the rank test takes polynomial time.
-/

noncomputable section

namespace LinearLength
open Complexity Finset Submodule

variable {F K : Type} [Field F] [Bits K]

/-- It is enough to multiply by generators of the multipliers. -/
theorem products_span {ι E : Type} (G : ι → E → F) (z : E → K) :
    products (span F (Set.range G)) z =
      span F (Set.range fun (p : ι × Idx K) e => G p.1 e * (bit p.2 (z e)).val) := by
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro _ ⟨β, multiplier, t, rfl⟩
    refine span_mono ?_ (apply_mem_span_image_of_mem_span (.mulRight F fun e => ((bit t (z e)).val : F)) multiplier)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨(i, t), rfl⟩
  · rintro _ ⟨⟨i, t⟩, rfl⟩
    exact ⟨G i, subset_span ⟨i, rfl⟩, t, rfl⟩

/-- The corank is that of a matrix with one row for each generator and each bit. -/
theorem corank_span {ι E : Type} [DecidableEq E] (G : ι → E → F) (C : Finset E) (z : E → K) :
    corank (span F (Set.range G)) C z = #C - Module.finrank F
      (span F (Set.range fun (p : ι × Idx K) e => if e ∈ C then G p.1 e * (bit p.2 (z e)).val else 0)) := by
  rw [corank, products_span, restricted_span, ← Set.range_comp]
  congr!
  simp [Set.indicator_apply]

variable [Finite F] [Coded F] [Finite K] [Faithful K] [Coded K] [Coded (Idx K)] {α : Type} {k : ℕ}

variable (K) in
/-- **The corank is computed in polynomial time,** given the set `C` and the word `z`. -/
theorem Computed.ptime_corank {e : α → Tree} {H : α → Hypergraph k} [∀ a, Coded (H a).Edge]
    [∀ a, Coded (H a).Unknown] {T : ∀ a, LinearCode F (H a).Edge} (computed : Computed e H T) :
    PTime (ext e fun a => Finset (H a).Edge × ((H a).Edge → K)) fun p => corank (T p.1) p.2.1 p.2.2 := by
  classical
  obtain ⟨G, generators, spans⟩ := computed.generators
  have edges := computed.edges
  have bits := (PSpace.const K (e := e)).read
  simp only [← spans, corank_span]
  ptime

/-- A circuit can have the multipliers and the threshold built in, so it can run the rank test on any hypergraph. -/
theorem exists_rankTest_circuits (H : α → Hypergraph k) (T : ∀ a, LinearCode F (H a).Edge)
    (few_unknowns : ∀ a, Fintype.card (H a).Unknown ≤ (H a).M) {τ : ℝ} (le_one : τ ≤ 1) :
    ∃ c, ∀ a, HasCirc (fun z : (H a).Edge → K => if τ * (H a).M ≤ corank (T a) univ z then (1 : F2) else 0)
      (((H a).M + 2) ^ c) := by
  -- The advice `e₁` holds the threshold, and `e₂` adds the multipliers. Both have polynomial length.
  have few : PBound (fun a => enc (H a).M) fun a => (H a).M := PTime.pbound PTree.self
  have low (a : α) : ⌈τ * (H a).M⌉₊ ≤ (H a).M := Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) le_one)
  obtain ⟨e₁, input₁, short₁, threshold⟩ := exists_advised (few.of_le low).size_enc_nat
  obtain ⟨_, _, e₂, input₂, short₂, computed⟩ :=
    exists_computed_from_advice H T (few.pull id input₁) ((few.of_le few_unknowns).pull id input₁)
  -- With this advice, a machine runs the test, and a circuit simulates the machine.
  have edges := computed.edges
  have elimination := computed.ptime_corank K
  replace threshold : PTime e₂ fun a => ⌈τ * (H a).M⌉₊ := threshold.pull id input₂
  obtain ⟨size, polynomial, circuits⟩ := PTime.hasCirc (e := e₂)
    (f := fun a (z : (H a).Edge → K) => if ⌈τ * (H a).M⌉₊ ≤ corank (T a) univ z then (1 : F2) else 0)
    (by ptime) (by ptime) (by ptime)
  simp only [Nat.ceil_le] at circuits
  obtain ⟨c, small⟩ := exists_le_pow_of_pbound ((polynomial.pull_of_size id short₂).pull_of_size id short₁)
  exact ⟨c, fun a => (circuits a).mono (small a)⟩

end LinearLength
